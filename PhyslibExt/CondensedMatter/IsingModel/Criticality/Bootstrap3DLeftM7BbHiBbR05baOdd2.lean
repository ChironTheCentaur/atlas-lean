/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR05baCore

/-!
# Mixed Odd Chunk 2 for `[0.514625,0.515]x[1.375781,1.376484]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7hbbr_05ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hbbr_05ba_od2_0 :
    m7hbbr_05ba_odBoxOk 2
      ⟨48, 49, 16, 45, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_1 :
    m7hbbr_05ba_odBoxOk 2
      ⟨98, 99, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_2 :
    m7hbbr_05ba_odBoxOk 2
      ⟨99, 100, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_3 :
    m7hbbr_05ba_odBoxOk 2
      ⟨100, 101, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_4 :
    m7hbbr_05ba_odBoxOk 2
      ⟨101, 102, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_5 :
    m7hbbr_05ba_odBoxOk 2
      ⟨102, 103, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_6 :
    m7hbbr_05ba_odBoxOk 2
      ⟨103, 104, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_7 :
    m7hbbr_05ba_odBoxOk 2
      ⟨104, 105, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_8 :
    m7hbbr_05ba_odBoxOk 2
      ⟨105, 106, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_9 :
    m7hbbr_05ba_odBoxOk 2
      ⟨106, 107, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_10 :
    m7hbbr_05ba_odBoxOk 2
      ⟨107, 108, 32, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_11 :
    m7hbbr_05ba_odBoxOk 2
      ⟨108, 109, 32, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_12 :
    m7hbbr_05ba_odBoxOk 2
      ⟨218, 219, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_13 :
    m7hbbr_05ba_odBoxOk 2
      ⟨219, 220, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_14 :
    m7hbbr_05ba_odBoxOk 2
      ⟨220, 221, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_15 :
    m7hbbr_05ba_odBoxOk 2
      ⟨221, 222, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_16 :
    m7hbbr_05ba_odBoxOk 2
      ⟨222, 223, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_17 :
    m7hbbr_05ba_odBoxOk 2
      ⟨223, 224, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_18 :
    m7hbbr_05ba_odBoxOk 2
      ⟨448, 449, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_19 :
    m7hbbr_05ba_odBoxOk 2
      ⟨449, 450, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_20 :
    m7hbbr_05ba_odBoxOk 2
      ⟨450, 451, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_21 :
    m7hbbr_05ba_odBoxOk 2
      ⟨451, 452, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_22 :
    m7hbbr_05ba_odBoxOk 2
      ⟨452, 453, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_23 :
    m7hbbr_05ba_odBoxOk 2
      ⟨453, 454, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_24 :
    m7hbbr_05ba_odBoxOk 2
      ⟨454, 455, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_25 :
    m7hbbr_05ba_odBoxOk 2
      ⟨455, 456, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_26 :
    m7hbbr_05ba_odBoxOk 2
      ⟨456, 457, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_27 :
    m7hbbr_05ba_odBoxOk 2
      ⟨457, 458, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_28 :
    m7hbbr_05ba_odBoxOk 2
      ⟨458, 459, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_29 :
    m7hbbr_05ba_odBoxOk 2
      ⟨459, 460, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_30 :
    m7hbbr_05ba_odBoxOk 2
      ⟨460, 461, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_31 :
    m7hbbr_05ba_odBoxOk 2
      ⟨461, 462, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_32 :
    m7hbbr_05ba_odBoxOk 2
      ⟨462, 463, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_33 :
    m7hbbr_05ba_odBoxOk 2
      ⟨463, 464, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_34 :
    m7hbbr_05ba_odBoxOk 2
      ⟨464, 465, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_35 :
    m7hbbr_05ba_odBoxOk 2
      ⟨465, 466, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_36 :
    m7hbbr_05ba_odBoxOk 2
      ⟨466, 467, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_37 :
    m7hbbr_05ba_odBoxOk 2
      ⟨467, 468, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_38 :
    m7hbbr_05ba_odBoxOk 2
      ⟨468, 469, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_39 :
    m7hbbr_05ba_odBoxOk 2
      ⟨469, 470, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_40 :
    m7hbbr_05ba_odBoxOk 2
      ⟨470, 471, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_41 :
    m7hbbr_05ba_odBoxOk 2
      ⟨471, 472, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_42 :
    m7hbbr_05ba_odBoxOk 2
      ⟨472, 473, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_43 :
    m7hbbr_05ba_odBoxOk 2
      ⟨473, 474, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_44 :
    m7hbbr_05ba_odBoxOk 2
      ⟨474, 475, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_45 :
    m7hbbr_05ba_odBoxOk 2
      ⟨475, 476, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_46 :
    m7hbbr_05ba_odBoxOk 2
      ⟨476, 477, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_47 :
    m7hbbr_05ba_odBoxOk 2
      ⟨477, 478, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_48 :
    m7hbbr_05ba_odBoxOk 2
      ⟨478, 479, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_49 :
    m7hbbr_05ba_odBoxOk 2
      ⟨479, 480, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_50 :
    m7hbbr_05ba_odBoxOk 2
      ⟨480, 481, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_51 :
    m7hbbr_05ba_odBoxOk 2
      ⟨481, 482, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_52 :
    m7hbbr_05ba_odBoxOk 2
      ⟨482, 483, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_53 :
    m7hbbr_05ba_odBoxOk 2
      ⟨483, 484, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_54 :
    m7hbbr_05ba_odBoxOk 2
      ⟨484, 485, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_55 :
    m7hbbr_05ba_odBoxOk 2
      ⟨485, 486, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_56 :
    m7hbbr_05ba_odBoxOk 2
      ⟨486, 487, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_57 :
    m7hbbr_05ba_odBoxOk 2
      ⟨487, 488, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_58 :
    m7hbbr_05ba_odBoxOk 2
      ⟨488, 489, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_59 :
    m7hbbr_05ba_odBoxOk 2
      ⟨489, 490, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_60 :
    m7hbbr_05ba_odBoxOk 2
      ⟨490, 491, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_61 :
    m7hbbr_05ba_odBoxOk 2
      ⟨491, 492, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_62 :
    m7hbbr_05ba_odBoxOk 2
      ⟨492, 493, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_63 :
    m7hbbr_05ba_odBoxOk 2
      ⟨493, 494, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_64 :
    m7hbbr_05ba_odBoxOk 2
      ⟨494, 495, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_65 :
    m7hbbr_05ba_odBoxOk 2
      ⟨495, 496, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_66 :
    m7hbbr_05ba_odBoxOk 2
      ⟨496, 497, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_67 :
    m7hbbr_05ba_odBoxOk 2
      ⟨497, 498, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_68 :
    m7hbbr_05ba_odBoxOk 2
      ⟨498, 499, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_69 :
    m7hbbr_05ba_odBoxOk 2
      ⟨499, 500, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_70 :
    m7hbbr_05ba_odBoxOk 2
      ⟨500, 501, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_71 :
    m7hbbr_05ba_odBoxOk 2
      ⟨501, 502, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_72 :
    m7hbbr_05ba_odBoxOk 2
      ⟨502, 503, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_73 :
    m7hbbr_05ba_odBoxOk 2
      ⟨503, 504, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_74 :
    m7hbbr_05ba_odBoxOk 2
      ⟨504, 505, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_75 :
    m7hbbr_05ba_odBoxOk 2
      ⟨505, 506, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_76 :
    m7hbbr_05ba_odBoxOk 2
      ⟨506, 507, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_77 :
    m7hbbr_05ba_odBoxOk 2
      ⟨507, 508, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_78 :
    m7hbbr_05ba_odBoxOk 2
      ⟨508, 509, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_79 :
    m7hbbr_05ba_odBoxOk 2
      ⟨509, 510, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_80 :
    m7hbbr_05ba_odBoxOk 2
      ⟨510, 511, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_81 :
    m7hbbr_05ba_odBoxOk 2
      ⟨511, 512, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_82 :
    m7hbbr_05ba_odBoxOk 2
      ⟨512, 513, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_83 :
    m7hbbr_05ba_odBoxOk 2
      ⟨513, 514, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_84 :
    m7hbbr_05ba_odBoxOk 2
      ⟨514, 515, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_85 :
    m7hbbr_05ba_odBoxOk 2
      ⟨515, 516, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_86 :
    m7hbbr_05ba_odBoxOk 2
      ⟨516, 517, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_87 :
    m7hbbr_05ba_odBoxOk 2
      ⟨517, 518, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_88 :
    m7hbbr_05ba_odBoxOk 2
      ⟨518, 519, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_89 :
    m7hbbr_05ba_odBoxOk 2
      ⟨519, 520, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_90 :
    m7hbbr_05ba_odBoxOk 2
      ⟨520, 521, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_91 :
    m7hbbr_05ba_odBoxOk 2
      ⟨521, 522, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_92 :
    m7hbbr_05ba_odBoxOk 2
      ⟨522, 523, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_93 :
    m7hbbr_05ba_odBoxOk 2
      ⟨523, 524, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_94 :
    m7hbbr_05ba_odBoxOk 2
      ⟨524, 525, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_95 :
    m7hbbr_05ba_odBoxOk 2
      ⟨525, 526, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_96 :
    m7hbbr_05ba_odBoxOk 2
      ⟨526, 527, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_97 :
    m7hbbr_05ba_odBoxOk 2
      ⟨527, 528, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_98 :
    m7hbbr_05ba_odBoxOk 2
      ⟨528, 529, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_99 :
    m7hbbr_05ba_odBoxOk 2
      ⟨529, 530, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_100 :
    m7hbbr_05ba_odBoxOk 2
      ⟨530, 531, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_101 :
    m7hbbr_05ba_odBoxOk 2
      ⟨531, 532, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_102 :
    m7hbbr_05ba_odBoxOk 2
      ⟨532, 533, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_103 :
    m7hbbr_05ba_odBoxOk 2
      ⟨533, 534, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_104 :
    m7hbbr_05ba_odBoxOk 2
      ⟨534, 535, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_105 :
    m7hbbr_05ba_odBoxOk 2
      ⟨535, 536, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_106 :
    m7hbbr_05ba_odBoxOk 2
      ⟨536, 537, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_107 :
    m7hbbr_05ba_odBoxOk 2
      ⟨537, 538, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_108 :
    m7hbbr_05ba_odBoxOk 2
      ⟨538, 539, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_109 :
    m7hbbr_05ba_odBoxOk 2
      ⟨539, 540, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_110 :
    m7hbbr_05ba_odBoxOk 2
      ⟨540, 541, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_111 :
    m7hbbr_05ba_odBoxOk 2
      ⟨541, 542, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_112 :
    m7hbbr_05ba_odBoxOk 2
      ⟨542, 543, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_113 :
    m7hbbr_05ba_odBoxOk 2
      ⟨543, 544, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_114 :
    m7hbbr_05ba_odBoxOk 2
      ⟨544, 545, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_115 :
    m7hbbr_05ba_odBoxOk 2
      ⟨545, 546, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_116 :
    m7hbbr_05ba_odBoxOk 2
      ⟨546, 547, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_117 :
    m7hbbr_05ba_odBoxOk 2
      ⟨547, 548, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_118 :
    m7hbbr_05ba_odBoxOk 2
      ⟨548, 549, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_119 :
    m7hbbr_05ba_odBoxOk 2
      ⟨549, 550, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_120 :
    m7hbbr_05ba_odBoxOk 2
      ⟨550, 551, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_121 :
    m7hbbr_05ba_odBoxOk 2
      ⟨551, 552, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_122 :
    m7hbbr_05ba_odBoxOk 2
      ⟨552, 553, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_123 :
    m7hbbr_05ba_odBoxOk 2
      ⟨553, 554, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_124 :
    m7hbbr_05ba_odBoxOk 2
      ⟨554, 555, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_125 :
    m7hbbr_05ba_odBoxOk 2
      ⟨555, 556, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_126 :
    m7hbbr_05ba_odBoxOk 2
      ⟨556, 557, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_127 :
    m7hbbr_05ba_odBoxOk 2
      ⟨557, 558, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_128 :
    m7hbbr_05ba_odBoxOk 2
      ⟨558, 559, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_129 :
    m7hbbr_05ba_odBoxOk 2
      ⟨559, 560, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_130 :
    m7hbbr_05ba_odBoxOk 2
      ⟨560, 561, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_131 :
    m7hbbr_05ba_odBoxOk 2
      ⟨561, 562, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_132 :
    m7hbbr_05ba_odBoxOk 2
      ⟨562, 563, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_133 :
    m7hbbr_05ba_odBoxOk 2
      ⟨563, 564, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_134 :
    m7hbbr_05ba_odBoxOk 2
      ⟨564, 565, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_135 :
    m7hbbr_05ba_odBoxOk 2
      ⟨565, 567, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_136 :
    m7hbbr_05ba_odBoxOk 2
      ⟨567, 569, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_137 :
    m7hbbr_05ba_odBoxOk 2
      ⟨569, 571, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_138 :
    m7hbbr_05ba_odBoxOk 2
      ⟨571, 573, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_139 :
    m7hbbr_05ba_odBoxOk 2
      ⟨573, 575, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_140 :
    m7hbbr_05ba_odBoxOk 2
      ⟨575, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_141 :
    m7hbbr_05ba_odBoxOk 2
      ⟨577, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_142 :
    m7hbbr_05ba_odBoxOk 2
      ⟨579, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_143 :
    m7hbbr_05ba_odBoxOk 2
      ⟨581, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_144 :
    m7hbbr_05ba_odBoxOk 2
      ⟨583, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_145 :
    m7hbbr_05ba_odBoxOk 2
      ⟨585, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_146 :
    m7hbbr_05ba_odBoxOk 2
      ⟨587, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_147 :
    m7hbbr_05ba_odBoxOk 2
      ⟨589, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_148 :
    m7hbbr_05ba_odBoxOk 2
      ⟨591, 593, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_149 :
    m7hbbr_05ba_odBoxOk 2
      ⟨593, 595, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_150 :
    m7hbbr_05ba_odBoxOk 2
      ⟨595, 597, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_151 :
    m7hbbr_05ba_odBoxOk 2
      ⟨597, 599, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_152 :
    m7hbbr_05ba_odBoxOk 2
      ⟨599, 601, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_153 :
    m7hbbr_05ba_odBoxOk 2
      ⟨601, 603, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_154 :
    m7hbbr_05ba_odBoxOk 2
      ⟨603, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_155 :
    m7hbbr_05ba_odBoxOk 2
      ⟨605, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_156 :
    m7hbbr_05ba_odBoxOk 2
      ⟨609, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_157 :
    m7hbbr_05ba_odBoxOk 2
      ⟨613, 617, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_158 :
    m7hbbr_05ba_odBoxOk 2
      ⟨617, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_159 :
    m7hbbr_05ba_odBoxOk 2
      ⟨621, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_160 :
    m7hbbr_05ba_odBoxOk 2
      ⟨625, 629, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_161 :
    m7hbbr_05ba_odBoxOk 2
      ⟨629, 633, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_162 :
    m7hbbr_05ba_odBoxOk 2
      ⟨633, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_163 :
    m7hbbr_05ba_odBoxOk 2
      ⟨637, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_164 :
    m7hbbr_05ba_odBoxOk 2
      ⟨641, 645, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_165 :
    m7hbbr_05ba_odBoxOk 2
      ⟨645, 649, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_166 :
    m7hbbr_05ba_odBoxOk 2
      ⟨649, 653, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_167 :
    m7hbbr_05ba_odBoxOk 2
      ⟨653, 657, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_168 :
    m7hbbr_05ba_odBoxOk 2
      ⟨657, 661, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_169 :
    m7hbbr_05ba_odBoxOk 2
      ⟨661, 665, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_170 :
    m7hbbr_05ba_odBoxOk 2
      ⟨665, 669, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_171 :
    m7hbbr_05ba_odBoxOk 2
      ⟨669, 673, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_172 :
    m7hbbr_05ba_odBoxOk 2
      ⟨673, 677, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_173 :
    m7hbbr_05ba_odBoxOk 2
      ⟨677, 681, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_174 :
    m7hbbr_05ba_odBoxOk 2
      ⟨681, 685, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_175 :
    m7hbbr_05ba_odBoxOk 2
      ⟨685, 689, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_176 :
    m7hbbr_05ba_odBoxOk 2
      ⟨689, 693, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_177 :
    m7hbbr_05ba_odBoxOk 2
      ⟨693, 697, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_178 :
    m7hbbr_05ba_odBoxOk 2
      ⟨697, 701, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_179 :
    m7hbbr_05ba_odBoxOk 2
      ⟨701, 705, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_180 :
    m7hbbr_05ba_odBoxOk 2
      ⟨705, 709, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_181 :
    m7hbbr_05ba_odBoxOk 2
      ⟨709, 713, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_182 :
    m7hbbr_05ba_odBoxOk 2
      ⟨713, 717, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_183 :
    m7hbbr_05ba_odBoxOk 2
      ⟨717, 721, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_184 :
    m7hbbr_05ba_odBoxOk 2
      ⟨721, 725, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_185 :
    m7hbbr_05ba_odBoxOk 2
      ⟨725, 729, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_186 :
    m7hbbr_05ba_odBoxOk 2
      ⟨729, 733, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_187 :
    m7hbbr_05ba_odBoxOk 2
      ⟨733, 737, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_188 :
    m7hbbr_05ba_odBoxOk 2
      ⟨737, 741, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_189 :
    m7hbbr_05ba_odBoxOk 2
      ⟨741, 745, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_190 :
    m7hbbr_05ba_odBoxOk 2
      ⟨745, 749, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_191 :
    m7hbbr_05ba_odBoxOk 2
      ⟨749, 753, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_192 :
    m7hbbr_05ba_odBoxOk 2
      ⟨753, 757, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_193 :
    m7hbbr_05ba_odBoxOk 2
      ⟨757, 761, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_194 :
    m7hbbr_05ba_odBoxOk 2
      ⟨761, 765, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_195 :
    m7hbbr_05ba_odBoxOk 2
      ⟨765, 769, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_196 :
    m7hbbr_05ba_odBoxOk 2
      ⟨769, 773, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_197 :
    m7hbbr_05ba_odBoxOk 2
      ⟨773, 777, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_198 :
    m7hbbr_05ba_odBoxOk 2
      ⟨777, 781, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_199 :
    m7hbbr_05ba_odBoxOk 2
      ⟨781, 785, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_200 :
    m7hbbr_05ba_odBoxOk 2
      ⟨785, 789, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_201 :
    m7hbbr_05ba_odBoxOk 2
      ⟨789, 793, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_202 :
    m7hbbr_05ba_odBoxOk 2
      ⟨793, 797, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_203 :
    m7hbbr_05ba_odBoxOk 2
      ⟨797, 801, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_204 :
    m7hbbr_05ba_odBoxOk 2
      ⟨801, 805, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_205 :
    m7hbbr_05ba_odBoxOk 2
      ⟨805, 809, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_206 :
    m7hbbr_05ba_odBoxOk 2
      ⟨809, 813, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_207 :
    m7hbbr_05ba_odBoxOk 2
      ⟨813, 817, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_208 :
    m7hbbr_05ba_odBoxOk 2
      ⟨817, 821, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_209 :
    m7hbbr_05ba_odBoxOk 2
      ⟨821, 825, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_210 :
    m7hbbr_05ba_odBoxOk 2
      ⟨825, 829, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_211 :
    m7hbbr_05ba_odBoxOk 2
      ⟨829, 833, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_212 :
    m7hbbr_05ba_odBoxOk 2
      ⟨833, 837, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_213 :
    m7hbbr_05ba_odBoxOk 2
      ⟨837, 841, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_214 :
    m7hbbr_05ba_odBoxOk 2
      ⟨841, 845, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_215 :
    m7hbbr_05ba_odBoxOk 2
      ⟨845, 849, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_216 :
    m7hbbr_05ba_odBoxOk 2
      ⟨849, 853, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_217 :
    m7hbbr_05ba_odBoxOk 2
      ⟨853, 857, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_218 :
    m7hbbr_05ba_odBoxOk 2
      ⟨857, 861, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_219 :
    m7hbbr_05ba_odBoxOk 2
      ⟨861, 865, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_220 :
    m7hbbr_05ba_odBoxOk 2
      ⟨865, 869, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_221 :
    m7hbbr_05ba_odBoxOk 2
      ⟨869, 873, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_222 :
    m7hbbr_05ba_odBoxOk 2
      ⟨873, 877, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_223 :
    m7hbbr_05ba_odBoxOk 2
      ⟨877, 881, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_224 :
    m7hbbr_05ba_odBoxOk 2
      ⟨881, 885, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_225 :
    m7hbbr_05ba_odBoxOk 2
      ⟨885, 889, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_226 :
    m7hbbr_05ba_odBoxOk 2
      ⟨889, 893, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_227 :
    m7hbbr_05ba_odBoxOk 2
      ⟨893, 897, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_228 :
    m7hbbr_05ba_odBoxOk 2
      ⟨897, 901, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_229 :
    m7hbbr_05ba_odBoxOk 2
      ⟨901, 905, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_230 :
    m7hbbr_05ba_odBoxOk 2
      ⟨905, 909, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_231 :
    m7hbbr_05ba_odBoxOk 2
      ⟨909, 913, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_232 :
    m7hbbr_05ba_odBoxOk 2
      ⟨913, 917, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_233 :
    m7hbbr_05ba_odBoxOk 2
      ⟨917, 921, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_234 :
    m7hbbr_05ba_odBoxOk 2
      ⟨921, 925, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_235 :
    m7hbbr_05ba_odBoxOk 2
      ⟨925, 929, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_236 :
    m7hbbr_05ba_odBoxOk 2
      ⟨929, 933, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_237 :
    m7hbbr_05ba_odBoxOk 2
      ⟨933, 937, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_238 :
    m7hbbr_05ba_odBoxOk 2
      ⟨937, 941, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_239 :
    m7hbbr_05ba_odBoxOk 2
      ⟨941, 945, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_240 :
    m7hbbr_05ba_odBoxOk 2
      ⟨945, 949, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_241 :
    m7hbbr_05ba_odBoxOk 2
      ⟨949, 953, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_242 :
    m7hbbr_05ba_odBoxOk 2
      ⟨953, 957, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_243 :
    m7hbbr_05ba_odBoxOk 2
      ⟨957, 961, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_244 :
    m7hbbr_05ba_odBoxOk 2
      ⟨961, 965, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_245 :
    m7hbbr_05ba_odBoxOk 2
      ⟨965, 969, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_246 :
    m7hbbr_05ba_odBoxOk 2
      ⟨969, 973, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_247 :
    m7hbbr_05ba_odBoxOk 2
      ⟨973, 981, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_248 :
    m7hbbr_05ba_odBoxOk 2
      ⟨981, 989, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_249 :
    m7hbbr_05ba_odBoxOk 2
      ⟨989, 997, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_250 :
    m7hbbr_05ba_odBoxOk 2
      ⟨997, 1005, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_251 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1005, 1013, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_252 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1013, 1021, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_253 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1021, 1029, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_254 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1029, 1037, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_255 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1037, 1045, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_256 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1045, 1053, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_257 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1053, 1061, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_258 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1061, 1069, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_259 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1069, 1077, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_260 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1077, 1085, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_261 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1085, 1093, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_262 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1093, 1101, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_263 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1101, 1109, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_264 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1109, 1125, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_265 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1125, 1141, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_266 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1141, 1157, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_267 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1157, 1173, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_268 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1173, 1189, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_269 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1189, 1205, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_270 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1205, 1221, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_271 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1221, 1237, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_272 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1237, 1253, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_273 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1253, 1269, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_274 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1269, 1285, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_275 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1285, 1301, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_276 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1301, 1317, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_277 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1317, 1333, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_278 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1333, 1365, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_279 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1365, 1397, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_280 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1397, 1429, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_281 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1429, 1461, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_282 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1461, 1493, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_283 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1493, 1525, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_284 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1525, 1557, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_285 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1557, 1589, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_286 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1589, 1621, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_287 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1621, 1653, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_288 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1653, 1685, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_289 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1685, 1717, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_290 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1717, 1749, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_291 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1749, 1781, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_292 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1781, 1845, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_293 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1845, 1909, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_294 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1909, 1973, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_295 :
    m7hbbr_05ba_odBoxOk 2
      ⟨1973, 2037, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_296 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2037, 2101, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_297 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2101, 2165, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_298 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2165, 2229, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_299 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2229, 2293, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_300 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2293, 2357, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_301 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2357, 2421, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_302 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2421, 2485, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_303 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2485, 2549, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_304 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2549, 2613, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_305 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2613, 2677, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_306 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2677, 2805, 128, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_307 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2805, 2933, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_308 :
    m7hbbr_05ba_odBoxOk 2
      ⟨2933, 3061, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_309 :
    m7hbbr_05ba_odBoxOk 2
      ⟨3061, 3189, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_310 :
    m7hbbr_05ba_odBoxOk 2
      ⟨3189, 3317, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_311 :
    m7hbbr_05ba_odBoxOk 2
      ⟨3317, 3445, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_312 :
    m7hbbr_05ba_odBoxOk 2
      ⟨3445, 3573, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_313 :
    m7hbbr_05ba_odBoxOk 2
      ⟨3573, 3701, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_314 :
    m7hbbr_05ba_odBoxOk 2
      ⟨3701, 3829, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_315 :
    m7hbbr_05ba_odBoxOk 2
      ⟨3829, 3957, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_316 :
    m7hbbr_05ba_odBoxOk 2
      ⟨3957, 4085, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_317 :
    m7hbbr_05ba_odBoxOk 2
      ⟨4085, 4213, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_318 :
    m7hbbr_05ba_odBoxOk 2
      ⟨4213, 4341, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_319 :
    m7hbbr_05ba_odBoxOk 2
      ⟨4341, 4469, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_320 :
    m7hbbr_05ba_odBoxOk 2
      ⟨4469, 4725, 128, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_321 :
    m7hbbr_05ba_odBoxOk 2
      ⟨4725, 4981, 128, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_322 :
    m7hbbr_05ba_odBoxOk 2
      ⟨4981, 5237, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_323 :
    m7hbbr_05ba_odBoxOk 2
      ⟨5237, 5493, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_324 :
    m7hbbr_05ba_odBoxOk 2
      ⟨5493, 5749, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_325 :
    m7hbbr_05ba_odBoxOk 2
      ⟨11498, 11893, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_326 :
    m7hbbr_05ba_odBoxOk 2
      ⟨11893, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 2
      48 1
      490 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 2
      48 1
      3 1 (m7hbbr_05ba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_59 <|
  hr
private theorem m7hbbr_05ba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 2
      48 1
      550 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 2
      48 1
      490 128 (m7hbbr_05ba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_119 <|
  hr
private theorem m7hbbr_05ba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 2
      48 1
      705 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 2
      48 1
      550 128 (m7hbbr_05ba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_179 <|
  hr
private theorem m7hbbr_05ba_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 2
      48 1
      945 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 2
      48 1
      705 128 (m7hbbr_05ba_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_239 <|
  hr
private theorem m7hbbr_05ba_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 2
      48 1
      2293 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 2
      48 1
      945 128 (m7hbbr_05ba_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_299 <|
  hr
private theorem m7hbbr_05ba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 2
      48 1
      2293 128 m7hbbr_05ba_od2_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od2_326 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hbbr_05ba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 2
      48 1
      3 1 m7hbbr_05ba_od2_boxes = true :=
  m7hbbr_05ba_od2_ok_s0 <|
  m7hbbr_05ba_od2_ok_s1 <|
  m7hbbr_05ba_od2_ok_s2 <|
  m7hbbr_05ba_od2_ok_s3 <|
  m7hbbr_05ba_od2_ok_s4 <|
  m7hbbr_05ba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
