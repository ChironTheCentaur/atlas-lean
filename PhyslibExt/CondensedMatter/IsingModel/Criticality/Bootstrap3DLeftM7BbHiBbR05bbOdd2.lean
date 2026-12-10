/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR05bbCore

/-!
# Mixed Odd Chunk 2 for `[0.514625,0.515]x[1.376484,1.377188]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7hbbr_05bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hbbr_05bb_od2_0 :
    m7hbbr_05bb_odBoxOk 2
      ⟨48, 49, 16, 45, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_1 :
    m7hbbr_05bb_odBoxOk 2
      ⟨98, 99, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_2 :
    m7hbbr_05bb_odBoxOk 2
      ⟨99, 100, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_3 :
    m7hbbr_05bb_odBoxOk 2
      ⟨100, 101, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_4 :
    m7hbbr_05bb_odBoxOk 2
      ⟨101, 102, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_5 :
    m7hbbr_05bb_odBoxOk 2
      ⟨102, 103, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_6 :
    m7hbbr_05bb_odBoxOk 2
      ⟨103, 104, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_7 :
    m7hbbr_05bb_odBoxOk 2
      ⟨104, 105, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_8 :
    m7hbbr_05bb_odBoxOk 2
      ⟨105, 106, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_9 :
    m7hbbr_05bb_odBoxOk 2
      ⟨106, 107, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_10 :
    m7hbbr_05bb_odBoxOk 2
      ⟨107, 108, 32, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_11 :
    m7hbbr_05bb_odBoxOk 2
      ⟨108, 109, 32, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_12 :
    m7hbbr_05bb_odBoxOk 2
      ⟨218, 219, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_13 :
    m7hbbr_05bb_odBoxOk 2
      ⟨219, 220, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_14 :
    m7hbbr_05bb_odBoxOk 2
      ⟨220, 221, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_15 :
    m7hbbr_05bb_odBoxOk 2
      ⟨221, 222, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_16 :
    m7hbbr_05bb_odBoxOk 2
      ⟨222, 223, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_17 :
    m7hbbr_05bb_odBoxOk 2
      ⟨223, 224, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_18 :
    m7hbbr_05bb_odBoxOk 2
      ⟨448, 449, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_19 :
    m7hbbr_05bb_odBoxOk 2
      ⟨449, 450, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_20 :
    m7hbbr_05bb_odBoxOk 2
      ⟨450, 451, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_21 :
    m7hbbr_05bb_odBoxOk 2
      ⟨451, 452, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_22 :
    m7hbbr_05bb_odBoxOk 2
      ⟨452, 453, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_23 :
    m7hbbr_05bb_odBoxOk 2
      ⟨453, 454, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_24 :
    m7hbbr_05bb_odBoxOk 2
      ⟨454, 455, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_25 :
    m7hbbr_05bb_odBoxOk 2
      ⟨455, 456, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_26 :
    m7hbbr_05bb_odBoxOk 2
      ⟨456, 457, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_27 :
    m7hbbr_05bb_odBoxOk 2
      ⟨457, 458, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_28 :
    m7hbbr_05bb_odBoxOk 2
      ⟨458, 459, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_29 :
    m7hbbr_05bb_odBoxOk 2
      ⟨459, 460, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_30 :
    m7hbbr_05bb_odBoxOk 2
      ⟨460, 461, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_31 :
    m7hbbr_05bb_odBoxOk 2
      ⟨461, 462, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_32 :
    m7hbbr_05bb_odBoxOk 2
      ⟨462, 463, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_33 :
    m7hbbr_05bb_odBoxOk 2
      ⟨463, 464, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_34 :
    m7hbbr_05bb_odBoxOk 2
      ⟨464, 465, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_35 :
    m7hbbr_05bb_odBoxOk 2
      ⟨465, 466, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_36 :
    m7hbbr_05bb_odBoxOk 2
      ⟨466, 467, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_37 :
    m7hbbr_05bb_odBoxOk 2
      ⟨467, 468, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_38 :
    m7hbbr_05bb_odBoxOk 2
      ⟨468, 469, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_39 :
    m7hbbr_05bb_odBoxOk 2
      ⟨469, 470, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_40 :
    m7hbbr_05bb_odBoxOk 2
      ⟨470, 471, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_41 :
    m7hbbr_05bb_odBoxOk 2
      ⟨471, 472, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_42 :
    m7hbbr_05bb_odBoxOk 2
      ⟨472, 473, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_43 :
    m7hbbr_05bb_odBoxOk 2
      ⟨473, 474, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_44 :
    m7hbbr_05bb_odBoxOk 2
      ⟨474, 475, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_45 :
    m7hbbr_05bb_odBoxOk 2
      ⟨475, 476, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_46 :
    m7hbbr_05bb_odBoxOk 2
      ⟨476, 477, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_47 :
    m7hbbr_05bb_odBoxOk 2
      ⟨477, 478, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_48 :
    m7hbbr_05bb_odBoxOk 2
      ⟨478, 479, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_49 :
    m7hbbr_05bb_odBoxOk 2
      ⟨479, 480, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_50 :
    m7hbbr_05bb_odBoxOk 2
      ⟨480, 481, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_51 :
    m7hbbr_05bb_odBoxOk 2
      ⟨481, 482, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_52 :
    m7hbbr_05bb_odBoxOk 2
      ⟨482, 483, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_53 :
    m7hbbr_05bb_odBoxOk 2
      ⟨483, 484, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_54 :
    m7hbbr_05bb_odBoxOk 2
      ⟨484, 485, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_55 :
    m7hbbr_05bb_odBoxOk 2
      ⟨485, 486, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_56 :
    m7hbbr_05bb_odBoxOk 2
      ⟨486, 487, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_57 :
    m7hbbr_05bb_odBoxOk 2
      ⟨487, 488, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_58 :
    m7hbbr_05bb_odBoxOk 2
      ⟨488, 489, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_59 :
    m7hbbr_05bb_odBoxOk 2
      ⟨489, 490, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_60 :
    m7hbbr_05bb_odBoxOk 2
      ⟨490, 491, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_61 :
    m7hbbr_05bb_odBoxOk 2
      ⟨491, 492, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_62 :
    m7hbbr_05bb_odBoxOk 2
      ⟨492, 493, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_63 :
    m7hbbr_05bb_odBoxOk 2
      ⟨493, 494, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_64 :
    m7hbbr_05bb_odBoxOk 2
      ⟨494, 495, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_65 :
    m7hbbr_05bb_odBoxOk 2
      ⟨495, 496, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_66 :
    m7hbbr_05bb_odBoxOk 2
      ⟨496, 497, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_67 :
    m7hbbr_05bb_odBoxOk 2
      ⟨497, 498, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_68 :
    m7hbbr_05bb_odBoxOk 2
      ⟨498, 499, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_69 :
    m7hbbr_05bb_odBoxOk 2
      ⟨499, 500, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_70 :
    m7hbbr_05bb_odBoxOk 2
      ⟨500, 501, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_71 :
    m7hbbr_05bb_odBoxOk 2
      ⟨501, 502, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_72 :
    m7hbbr_05bb_odBoxOk 2
      ⟨502, 503, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_73 :
    m7hbbr_05bb_odBoxOk 2
      ⟨503, 504, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_74 :
    m7hbbr_05bb_odBoxOk 2
      ⟨504, 505, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_75 :
    m7hbbr_05bb_odBoxOk 2
      ⟨505, 506, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_76 :
    m7hbbr_05bb_odBoxOk 2
      ⟨506, 507, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_77 :
    m7hbbr_05bb_odBoxOk 2
      ⟨507, 508, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_78 :
    m7hbbr_05bb_odBoxOk 2
      ⟨508, 509, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_79 :
    m7hbbr_05bb_odBoxOk 2
      ⟨509, 510, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_80 :
    m7hbbr_05bb_odBoxOk 2
      ⟨510, 511, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_81 :
    m7hbbr_05bb_odBoxOk 2
      ⟨511, 512, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_82 :
    m7hbbr_05bb_odBoxOk 2
      ⟨512, 513, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_83 :
    m7hbbr_05bb_odBoxOk 2
      ⟨513, 514, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_84 :
    m7hbbr_05bb_odBoxOk 2
      ⟨514, 515, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_85 :
    m7hbbr_05bb_odBoxOk 2
      ⟨515, 516, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_86 :
    m7hbbr_05bb_odBoxOk 2
      ⟨516, 517, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_87 :
    m7hbbr_05bb_odBoxOk 2
      ⟨517, 518, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_88 :
    m7hbbr_05bb_odBoxOk 2
      ⟨518, 519, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_89 :
    m7hbbr_05bb_odBoxOk 2
      ⟨519, 520, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_90 :
    m7hbbr_05bb_odBoxOk 2
      ⟨520, 521, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_91 :
    m7hbbr_05bb_odBoxOk 2
      ⟨521, 522, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_92 :
    m7hbbr_05bb_odBoxOk 2
      ⟨522, 523, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_93 :
    m7hbbr_05bb_odBoxOk 2
      ⟨523, 524, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_94 :
    m7hbbr_05bb_odBoxOk 2
      ⟨524, 525, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_95 :
    m7hbbr_05bb_odBoxOk 2
      ⟨525, 526, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_96 :
    m7hbbr_05bb_odBoxOk 2
      ⟨526, 527, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_97 :
    m7hbbr_05bb_odBoxOk 2
      ⟨527, 528, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_98 :
    m7hbbr_05bb_odBoxOk 2
      ⟨528, 529, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_99 :
    m7hbbr_05bb_odBoxOk 2
      ⟨529, 530, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_100 :
    m7hbbr_05bb_odBoxOk 2
      ⟨530, 531, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_101 :
    m7hbbr_05bb_odBoxOk 2
      ⟨531, 532, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_102 :
    m7hbbr_05bb_odBoxOk 2
      ⟨532, 533, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_103 :
    m7hbbr_05bb_odBoxOk 2
      ⟨533, 534, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_104 :
    m7hbbr_05bb_odBoxOk 2
      ⟨534, 535, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_105 :
    m7hbbr_05bb_odBoxOk 2
      ⟨535, 536, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_106 :
    m7hbbr_05bb_odBoxOk 2
      ⟨536, 537, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_107 :
    m7hbbr_05bb_odBoxOk 2
      ⟨537, 538, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_108 :
    m7hbbr_05bb_odBoxOk 2
      ⟨538, 539, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_109 :
    m7hbbr_05bb_odBoxOk 2
      ⟨539, 540, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_110 :
    m7hbbr_05bb_odBoxOk 2
      ⟨540, 541, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_111 :
    m7hbbr_05bb_odBoxOk 2
      ⟨541, 542, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_112 :
    m7hbbr_05bb_odBoxOk 2
      ⟨542, 543, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_113 :
    m7hbbr_05bb_odBoxOk 2
      ⟨543, 544, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_114 :
    m7hbbr_05bb_odBoxOk 2
      ⟨544, 545, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_115 :
    m7hbbr_05bb_odBoxOk 2
      ⟨545, 546, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_116 :
    m7hbbr_05bb_odBoxOk 2
      ⟨546, 547, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_117 :
    m7hbbr_05bb_odBoxOk 2
      ⟨547, 548, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_118 :
    m7hbbr_05bb_odBoxOk 2
      ⟨548, 549, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_119 :
    m7hbbr_05bb_odBoxOk 2
      ⟨549, 550, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_120 :
    m7hbbr_05bb_odBoxOk 2
      ⟨550, 551, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_121 :
    m7hbbr_05bb_odBoxOk 2
      ⟨551, 552, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_122 :
    m7hbbr_05bb_odBoxOk 2
      ⟨552, 553, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_123 :
    m7hbbr_05bb_odBoxOk 2
      ⟨553, 554, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_124 :
    m7hbbr_05bb_odBoxOk 2
      ⟨554, 555, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_125 :
    m7hbbr_05bb_odBoxOk 2
      ⟨555, 556, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_126 :
    m7hbbr_05bb_odBoxOk 2
      ⟨556, 557, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_127 :
    m7hbbr_05bb_odBoxOk 2
      ⟨557, 558, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_128 :
    m7hbbr_05bb_odBoxOk 2
      ⟨558, 559, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_129 :
    m7hbbr_05bb_odBoxOk 2
      ⟨559, 560, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_130 :
    m7hbbr_05bb_odBoxOk 2
      ⟨560, 561, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_131 :
    m7hbbr_05bb_odBoxOk 2
      ⟨561, 562, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_132 :
    m7hbbr_05bb_odBoxOk 2
      ⟨281, 282, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_133 :
    m7hbbr_05bb_odBoxOk 2
      ⟨282, 283, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_134 :
    m7hbbr_05bb_odBoxOk 2
      ⟨283, 284, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_135 :
    m7hbbr_05bb_odBoxOk 2
      ⟨284, 285, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_136 :
    m7hbbr_05bb_odBoxOk 2
      ⟨285, 286, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_137 :
    m7hbbr_05bb_odBoxOk 2
      ⟨286, 287, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_138 :
    m7hbbr_05bb_odBoxOk 2
      ⟨287, 288, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_139 :
    m7hbbr_05bb_odBoxOk 2
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_140 :
    m7hbbr_05bb_odBoxOk 2
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_141 :
    m7hbbr_05bb_odBoxOk 2
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_142 :
    m7hbbr_05bb_odBoxOk 2
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_143 :
    m7hbbr_05bb_odBoxOk 2
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_144 :
    m7hbbr_05bb_odBoxOk 2
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_145 :
    m7hbbr_05bb_odBoxOk 2
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_146 :
    m7hbbr_05bb_odBoxOk 2
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_147 :
    m7hbbr_05bb_odBoxOk 2
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_148 :
    m7hbbr_05bb_odBoxOk 2
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_149 :
    m7hbbr_05bb_odBoxOk 2
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_150 :
    m7hbbr_05bb_odBoxOk 2
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_151 :
    m7hbbr_05bb_odBoxOk 2
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_152 :
    m7hbbr_05bb_odBoxOk 2
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_153 :
    m7hbbr_05bb_odBoxOk 2
      ⟨151, 152, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_154 :
    m7hbbr_05bb_odBoxOk 2
      ⟨152, 153, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_155 :
    m7hbbr_05bb_odBoxOk 2
      ⟨153, 154, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_156 :
    m7hbbr_05bb_odBoxOk 2
      ⟨154, 155, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_157 :
    m7hbbr_05bb_odBoxOk 2
      ⟨155, 156, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_158 :
    m7hbbr_05bb_odBoxOk 2
      ⟨156, 157, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_159 :
    m7hbbr_05bb_odBoxOk 2
      ⟨157, 158, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_160 :
    m7hbbr_05bb_odBoxOk 2
      ⟨158, 159, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_161 :
    m7hbbr_05bb_odBoxOk 2
      ⟨159, 160, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_162 :
    m7hbbr_05bb_odBoxOk 2
      ⟨160, 161, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_163 :
    m7hbbr_05bb_odBoxOk 2
      ⟨161, 162, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_164 :
    m7hbbr_05bb_odBoxOk 2
      ⟨162, 163, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_165 :
    m7hbbr_05bb_odBoxOk 2
      ⟨163, 164, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_166 :
    m7hbbr_05bb_odBoxOk 2
      ⟨164, 165, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_167 :
    m7hbbr_05bb_odBoxOk 2
      ⟨165, 166, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_168 :
    m7hbbr_05bb_odBoxOk 2
      ⟨166, 167, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_169 :
    m7hbbr_05bb_odBoxOk 2
      ⟨167, 168, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_170 :
    m7hbbr_05bb_odBoxOk 2
      ⟨168, 169, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_171 :
    m7hbbr_05bb_odBoxOk 2
      ⟨169, 170, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_172 :
    m7hbbr_05bb_odBoxOk 2
      ⟨170, 171, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_173 :
    m7hbbr_05bb_odBoxOk 2
      ⟨171, 172, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_174 :
    m7hbbr_05bb_odBoxOk 2
      ⟨172, 173, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_175 :
    m7hbbr_05bb_odBoxOk 2
      ⟨173, 174, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_176 :
    m7hbbr_05bb_odBoxOk 2
      ⟨174, 175, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_177 :
    m7hbbr_05bb_odBoxOk 2
      ⟨175, 176, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_178 :
    m7hbbr_05bb_odBoxOk 2
      ⟨176, 177, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_179 :
    m7hbbr_05bb_odBoxOk 2
      ⟨177, 178, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_180 :
    m7hbbr_05bb_odBoxOk 2
      ⟨178, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_181 :
    m7hbbr_05bb_odBoxOk 2
      ⟨179, 180, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_182 :
    m7hbbr_05bb_odBoxOk 2
      ⟨180, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_183 :
    m7hbbr_05bb_odBoxOk 2
      ⟨181, 182, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_184 :
    m7hbbr_05bb_odBoxOk 2
      ⟨182, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_185 :
    m7hbbr_05bb_odBoxOk 2
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_186 :
    m7hbbr_05bb_odBoxOk 2
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_187 :
    m7hbbr_05bb_odBoxOk 2
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_188 :
    m7hbbr_05bb_odBoxOk 2
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_189 :
    m7hbbr_05bb_odBoxOk 2
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_190 :
    m7hbbr_05bb_odBoxOk 2
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_191 :
    m7hbbr_05bb_odBoxOk 2
      ⟨189, 190, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_192 :
    m7hbbr_05bb_odBoxOk 2
      ⟨95, 96, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_193 :
    m7hbbr_05bb_odBoxOk 2
      ⟨96, 97, 16, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_194 :
    m7hbbr_05bb_odBoxOk 2
      ⟨97, 98, 16, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_195 :
    m7hbbr_05bb_odBoxOk 2
      ⟨98, 99, 16, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_196 :
    m7hbbr_05bb_odBoxOk 2
      ⟨99, 100, 16, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_197 :
    m7hbbr_05bb_odBoxOk 2
      ⟨100, 101, 16, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_198 :
    m7hbbr_05bb_odBoxOk 2
      ⟨202, 203, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_199 :
    m7hbbr_05bb_odBoxOk 2
      ⟨203, 204, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_200 :
    m7hbbr_05bb_odBoxOk 2
      ⟨204, 205, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_201 :
    m7hbbr_05bb_odBoxOk 2
      ⟨205, 206, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_202 :
    m7hbbr_05bb_odBoxOk 2
      ⟨206, 207, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_203 :
    m7hbbr_05bb_odBoxOk 2
      ⟨207, 208, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_204 :
    m7hbbr_05bb_odBoxOk 2
      ⟨208, 209, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_205 :
    m7hbbr_05bb_odBoxOk 2
      ⟨209, 210, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_206 :
    m7hbbr_05bb_odBoxOk 2
      ⟨210, 211, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_207 :
    m7hbbr_05bb_odBoxOk 2
      ⟨211, 212, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_208 :
    m7hbbr_05bb_odBoxOk 2
      ⟨212, 213, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_209 :
    m7hbbr_05bb_odBoxOk 2
      ⟨213, 214, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_210 :
    m7hbbr_05bb_odBoxOk 2
      ⟨214, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_211 :
    m7hbbr_05bb_odBoxOk 2
      ⟨215, 216, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_212 :
    m7hbbr_05bb_odBoxOk 2
      ⟨216, 217, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_213 :
    m7hbbr_05bb_odBoxOk 2
      ⟨217, 218, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_214 :
    m7hbbr_05bb_odBoxOk 2
      ⟨218, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_215 :
    m7hbbr_05bb_odBoxOk 2
      ⟨219, 220, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_216 :
    m7hbbr_05bb_odBoxOk 2
      ⟨220, 221, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_217 :
    m7hbbr_05bb_odBoxOk 2
      ⟨221, 222, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_218 :
    m7hbbr_05bb_odBoxOk 2
      ⟨222, 223, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_219 :
    m7hbbr_05bb_odBoxOk 2
      ⟨223, 224, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_220 :
    m7hbbr_05bb_odBoxOk 2
      ⟨224, 225, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_221 :
    m7hbbr_05bb_odBoxOk 2
      ⟨225, 226, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_222 :
    m7hbbr_05bb_odBoxOk 2
      ⟨226, 227, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_223 :
    m7hbbr_05bb_odBoxOk 2
      ⟨227, 228, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_224 :
    m7hbbr_05bb_odBoxOk 2
      ⟨228, 229, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_225 :
    m7hbbr_05bb_odBoxOk 2
      ⟨229, 230, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_226 :
    m7hbbr_05bb_odBoxOk 2
      ⟨230, 231, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_227 :
    m7hbbr_05bb_odBoxOk 2
      ⟨231, 232, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_228 :
    m7hbbr_05bb_odBoxOk 2
      ⟨232, 233, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_229 :
    m7hbbr_05bb_odBoxOk 2
      ⟨233, 234, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_230 :
    m7hbbr_05bb_odBoxOk 2
      ⟨234, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_231 :
    m7hbbr_05bb_odBoxOk 2
      ⟨235, 236, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_232 :
    m7hbbr_05bb_odBoxOk 2
      ⟨236, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_233 :
    m7hbbr_05bb_odBoxOk 2
      ⟨237, 238, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_234 :
    m7hbbr_05bb_odBoxOk 2
      ⟨238, 239, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_235 :
    m7hbbr_05bb_odBoxOk 2
      ⟨239, 240, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_236 :
    m7hbbr_05bb_odBoxOk 2
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_237 :
    m7hbbr_05bb_odBoxOk 2
      ⟨241, 242, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_238 :
    m7hbbr_05bb_odBoxOk 2
      ⟨121, 122, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_239 :
    m7hbbr_05bb_odBoxOk 2
      ⟨122, 123, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_240 :
    m7hbbr_05bb_odBoxOk 2
      ⟨123, 124, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_241 :
    m7hbbr_05bb_odBoxOk 2
      ⟨124, 125, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_242 :
    m7hbbr_05bb_odBoxOk 2
      ⟨125, 126, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_243 :
    m7hbbr_05bb_odBoxOk 2
      ⟨126, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_244 :
    m7hbbr_05bb_odBoxOk 2
      ⟨127, 128, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_245 :
    m7hbbr_05bb_odBoxOk 2
      ⟨128, 129, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_246 :
    m7hbbr_05bb_odBoxOk 2
      ⟨129, 130, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_247 :
    m7hbbr_05bb_odBoxOk 2
      ⟨130, 131, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_248 :
    m7hbbr_05bb_odBoxOk 2
      ⟨131, 132, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_249 :
    m7hbbr_05bb_odBoxOk 2
      ⟨132, 133, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_250 :
    m7hbbr_05bb_odBoxOk 2
      ⟨133, 134, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_251 :
    m7hbbr_05bb_odBoxOk 2
      ⟨134, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_252 :
    m7hbbr_05bb_odBoxOk 2
      ⟨135, 136, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_253 :
    m7hbbr_05bb_odBoxOk 2
      ⟨136, 137, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_254 :
    m7hbbr_05bb_odBoxOk 2
      ⟨137, 138, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_255 :
    m7hbbr_05bb_odBoxOk 2
      ⟨69, 70, 8, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_256 :
    m7hbbr_05bb_odBoxOk 2
      ⟨70, 71, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_257 :
    m7hbbr_05bb_odBoxOk 2
      ⟨71, 72, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_258 :
    m7hbbr_05bb_odBoxOk 2
      ⟨72, 73, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_259 :
    m7hbbr_05bb_odBoxOk 2
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_260 :
    m7hbbr_05bb_odBoxOk 2
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_261 :
    m7hbbr_05bb_odBoxOk 2
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_262 :
    m7hbbr_05bb_odBoxOk 2
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_263 :
    m7hbbr_05bb_odBoxOk 2
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_264 :
    m7hbbr_05bb_odBoxOk 2
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_265 :
    m7hbbr_05bb_odBoxOk 2
      ⟨79, 80, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_266 :
    m7hbbr_05bb_odBoxOk 2
      ⟨80, 81, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_267 :
    m7hbbr_05bb_odBoxOk 2
      ⟨81, 82, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_268 :
    m7hbbr_05bb_odBoxOk 2
      ⟨82, 83, 8, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_269 :
    m7hbbr_05bb_odBoxOk 2
      ⟨83, 84, 8, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_270 :
    m7hbbr_05bb_odBoxOk 2
      ⟨42, 43, 4, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_271 :
    m7hbbr_05bb_odBoxOk 2
      ⟨43, 44, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_272 :
    m7hbbr_05bb_odBoxOk 2
      ⟨44, 45, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_273 :
    m7hbbr_05bb_odBoxOk 2
      ⟨45, 46, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_274 :
    m7hbbr_05bb_odBoxOk 2
      ⟨46, 47, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_275 :
    m7hbbr_05bb_odBoxOk 2
      ⟨47, 48, 4, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_276 :
    m7hbbr_05bb_odBoxOk 2
      ⟨48, 49, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_277 :
    m7hbbr_05bb_odBoxOk 2
      ⟨49, 50, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_278 :
    m7hbbr_05bb_odBoxOk 2
      ⟨50, 51, 4, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_279 :
    m7hbbr_05bb_odBoxOk 2
      ⟨51, 52, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_280 :
    m7hbbr_05bb_odBoxOk 2
      ⟨52, 53, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_281 :
    m7hbbr_05bb_odBoxOk 2
      ⟨53, 54, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_282 :
    m7hbbr_05bb_odBoxOk 2
      ⟨54, 55, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_283 :
    m7hbbr_05bb_odBoxOk 2
      ⟨55, 56, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_284 :
    m7hbbr_05bb_odBoxOk 2
      ⟨28, 29, 2, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_285 :
    m7hbbr_05bb_odBoxOk 2
      ⟨29, 30, 2, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_286 :
    m7hbbr_05bb_odBoxOk 2
      ⟨30, 31, 2, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_287 :
    m7hbbr_05bb_odBoxOk 2
      ⟨31, 32, 2, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_288 :
    m7hbbr_05bb_odBoxOk 2
      ⟨32, 33, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_289 :
    m7hbbr_05bb_odBoxOk 2
      ⟨33, 34, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_290 :
    m7hbbr_05bb_odBoxOk 2
      ⟨34, 35, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_291 :
    m7hbbr_05bb_odBoxOk 2
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_292 :
    m7hbbr_05bb_odBoxOk 2
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_293 :
    m7hbbr_05bb_odBoxOk 2
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_294 :
    m7hbbr_05bb_odBoxOk 2
      ⟨38, 39, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_295 :
    m7hbbr_05bb_odBoxOk 2
      ⟨39, 40, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_296 :
    m7hbbr_05bb_odBoxOk 2
      ⟨40, 41, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_297 :
    m7hbbr_05bb_odBoxOk 2
      ⟨41, 42, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_298 :
    m7hbbr_05bb_odBoxOk 2
      ⟨21, 22, 1, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_299 :
    m7hbbr_05bb_odBoxOk 2
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_300 :
    m7hbbr_05bb_odBoxOk 2
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_301 :
    m7hbbr_05bb_odBoxOk 2
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_302 :
    m7hbbr_05bb_odBoxOk 2
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_303 :
    m7hbbr_05bb_odBoxOk 2
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_304 :
    m7hbbr_05bb_odBoxOk 2
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_305 :
    m7hbbr_05bb_odBoxOk 2
      ⟨28, 29, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_306 :
    m7hbbr_05bb_odBoxOk 2
      ⟨29, 30, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_307 :
    m7hbbr_05bb_odBoxOk 2
      ⟨30, 31, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_308 :
    m7hbbr_05bb_odBoxOk 2
      ⟨31, 32, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_309 :
    m7hbbr_05bb_odBoxOk 2
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_310 :
    m7hbbr_05bb_odBoxOk 2
      ⟨33, 34, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_311 :
    m7hbbr_05bb_odBoxOk 2
      ⟨34, 35, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_312 :
    m7hbbr_05bb_odBoxOk 2
      ⟨35, 37, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_313 :
    m7hbbr_05bb_odBoxOk 2
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_314 :
    m7hbbr_05bb_odBoxOk 2
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_315 :
    m7hbbr_05bb_odBoxOk 2
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_316 :
    m7hbbr_05bb_odBoxOk 2
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_317 :
    m7hbbr_05bb_odBoxOk 2
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_318 :
    m7hbbr_05bb_odBoxOk 2
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05bb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05bb_pPos m7hbbr_05bb_pNeg m7hbbr_05bb_pPosCol m7hbbr_05bb_pNegCol
      32936 32960 88095 88140 64000 2
      48 1
      490 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05bb_pPos m7hbbr_05bb_pNeg m7hbbr_05bb_pPosCol m7hbbr_05bb_pNegCol
      32936 32960 88095 88140 64000 2
      48 1
      3 1 (m7hbbr_05bb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_59 <|
  hr
private theorem m7hbbr_05bb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05bb_pPos m7hbbr_05bb_pNeg m7hbbr_05bb_pPosCol m7hbbr_05bb_pNegCol
      32936 32960 88095 88140 64000 2
      48 1
      550 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05bb_pPos m7hbbr_05bb_pNeg m7hbbr_05bb_pPosCol m7hbbr_05bb_pNegCol
      32936 32960 88095 88140 64000 2
      48 1
      490 128 (m7hbbr_05bb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_119 <|
  hr
private theorem m7hbbr_05bb_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05bb_pPos m7hbbr_05bb_pNeg m7hbbr_05bb_pPosCol m7hbbr_05bb_pNegCol
      32936 32960 88095 88140 64000 2
      48 1
      178 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05bb_pPos m7hbbr_05bb_pNeg m7hbbr_05bb_pPosCol m7hbbr_05bb_pNegCol
      32936 32960 88095 88140 64000 2
      48 1
      550 128 (m7hbbr_05bb_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_179 <|
  hr
private theorem m7hbbr_05bb_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05bb_pPos m7hbbr_05bb_pNeg m7hbbr_05bb_pPosCol m7hbbr_05bb_pNegCol
      32936 32960 88095 88140 64000 2
      48 1
      123 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05bb_pPos m7hbbr_05bb_pNeg m7hbbr_05bb_pPosCol m7hbbr_05bb_pNegCol
      32936 32960 88095 88140 64000 2
      48 1
      178 32 (m7hbbr_05bb_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_239 <|
  hr
private theorem m7hbbr_05bb_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05bb_pPos m7hbbr_05bb_pNeg m7hbbr_05bb_pPosCol m7hbbr_05bb_pNegCol
      32936 32960 88095 88140 64000 2
      48 1
      23 1 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05bb_pPos m7hbbr_05bb_pNeg m7hbbr_05bb_pPosCol m7hbbr_05bb_pNegCol
      32936 32960 88095 88140 64000 2
      48 1
      123 16 (m7hbbr_05bb_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_299 <|
  hr
private theorem m7hbbr_05bb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05bb_pPos m7hbbr_05bb_pNeg m7hbbr_05bb_pPosCol m7hbbr_05bb_pNegCol
      32936 32960 88095 88140 64000 2
      48 1
      23 1 m7hbbr_05bb_od2_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05bb_od2_318 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hbbr_05bb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05bb_pPos m7hbbr_05bb_pNeg m7hbbr_05bb_pPosCol m7hbbr_05bb_pNegCol
      32936 32960 88095 88140 64000 2
      48 1
      3 1 m7hbbr_05bb_od2_boxes = true :=
  m7hbbr_05bb_od2_ok_s0 <|
  m7hbbr_05bb_od2_ok_s1 <|
  m7hbbr_05bb_od2_ok_s2 <|
  m7hbbr_05bb_od2_ok_s3 <|
  m7hbbr_05bb_od2_ok_s4 <|
  m7hbbr_05bb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
