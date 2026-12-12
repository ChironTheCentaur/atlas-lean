/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR07aCore

/-!
# Mixed Odd Chunk 6 for `[0.51425,0.514625]x[1.378594,1.38]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m7hbbr_07a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hbbr_07a_od6_0 :
    m7hbbr_07a_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_1 :
    m7hbbr_07a_odBoxOk 6
      ⟨113, 114, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_2 :
    m7hbbr_07a_odBoxOk 6
      ⟨114, 115, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_3 :
    m7hbbr_07a_odBoxOk 6
      ⟨115, 116, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_4 :
    m7hbbr_07a_odBoxOk 6
      ⟨232, 233, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_5 :
    m7hbbr_07a_odBoxOk 6
      ⟨233, 234, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_6 :
    m7hbbr_07a_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_7 :
    m7hbbr_07a_odBoxOk 6
      ⟨235, 236, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_8 :
    m7hbbr_07a_odBoxOk 6
      ⟨236, 237, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_9 :
    m7hbbr_07a_odBoxOk 6
      ⟨237, 238, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_10 :
    m7hbbr_07a_odBoxOk 6
      ⟨238, 239, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_11 :
    m7hbbr_07a_odBoxOk 6
      ⟨239, 240, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_12 :
    m7hbbr_07a_odBoxOk 6
      ⟨480, 481, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_13 :
    m7hbbr_07a_odBoxOk 6
      ⟨481, 482, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_14 :
    m7hbbr_07a_odBoxOk 6
      ⟨482, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_15 :
    m7hbbr_07a_odBoxOk 6
      ⟨483, 484, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_16 :
    m7hbbr_07a_odBoxOk 6
      ⟨484, 485, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_17 :
    m7hbbr_07a_odBoxOk 6
      ⟨485, 486, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_18 :
    m7hbbr_07a_odBoxOk 6
      ⟨486, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_19 :
    m7hbbr_07a_odBoxOk 6
      ⟨487, 488, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_20 :
    m7hbbr_07a_odBoxOk 6
      ⟨488, 489, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_21 :
    m7hbbr_07a_odBoxOk 6
      ⟨489, 490, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_22 :
    m7hbbr_07a_odBoxOk 6
      ⟨490, 491, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_23 :
    m7hbbr_07a_odBoxOk 6
      ⟨491, 492, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_24 :
    m7hbbr_07a_odBoxOk 6
      ⟨492, 493, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_25 :
    m7hbbr_07a_odBoxOk 6
      ⟨493, 494, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_26 :
    m7hbbr_07a_odBoxOk 6
      ⟨494, 495, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_27 :
    m7hbbr_07a_odBoxOk 6
      ⟨495, 496, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_28 :
    m7hbbr_07a_odBoxOk 6
      ⟨496, 497, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_29 :
    m7hbbr_07a_odBoxOk 6
      ⟨497, 498, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_30 :
    m7hbbr_07a_odBoxOk 6
      ⟨498, 499, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_31 :
    m7hbbr_07a_odBoxOk 6
      ⟨499, 500, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_32 :
    m7hbbr_07a_odBoxOk 6
      ⟨500, 501, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_33 :
    m7hbbr_07a_odBoxOk 6
      ⟨501, 502, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_34 :
    m7hbbr_07a_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_35 :
    m7hbbr_07a_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_36 :
    m7hbbr_07a_odBoxOk 6
      ⟨504, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_37 :
    m7hbbr_07a_odBoxOk 6
      ⟨505, 506, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_38 :
    m7hbbr_07a_odBoxOk 6
      ⟨506, 507, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_39 :
    m7hbbr_07a_odBoxOk 6
      ⟨507, 508, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_40 :
    m7hbbr_07a_odBoxOk 6
      ⟨508, 509, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_41 :
    m7hbbr_07a_odBoxOk 6
      ⟨509, 510, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_42 :
    m7hbbr_07a_odBoxOk 6
      ⟨510, 511, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_43 :
    m7hbbr_07a_odBoxOk 6
      ⟨511, 513, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_44 :
    m7hbbr_07a_odBoxOk 6
      ⟨513, 515, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_45 :
    m7hbbr_07a_odBoxOk 6
      ⟨515, 517, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_46 :
    m7hbbr_07a_odBoxOk 6
      ⟨517, 519, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_47 :
    m7hbbr_07a_odBoxOk 6
      ⟨519, 521, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_48 :
    m7hbbr_07a_odBoxOk 6
      ⟨521, 523, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_49 :
    m7hbbr_07a_odBoxOk 6
      ⟨523, 525, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_50 :
    m7hbbr_07a_odBoxOk 6
      ⟨525, 527, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_51 :
    m7hbbr_07a_odBoxOk 6
      ⟨527, 529, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_52 :
    m7hbbr_07a_odBoxOk 6
      ⟨529, 531, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_53 :
    m7hbbr_07a_odBoxOk 6
      ⟨531, 533, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_54 :
    m7hbbr_07a_odBoxOk 6
      ⟨533, 535, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_55 :
    m7hbbr_07a_odBoxOk 6
      ⟨535, 537, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_56 :
    m7hbbr_07a_odBoxOk 6
      ⟨537, 539, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_57 :
    m7hbbr_07a_odBoxOk 6
      ⟨539, 541, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_58 :
    m7hbbr_07a_odBoxOk 6
      ⟨541, 543, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_59 :
    m7hbbr_07a_odBoxOk 6
      ⟨543, 545, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_60 :
    m7hbbr_07a_odBoxOk 6
      ⟨545, 547, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_61 :
    m7hbbr_07a_odBoxOk 6
      ⟨547, 549, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_62 :
    m7hbbr_07a_odBoxOk 6
      ⟨549, 551, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_63 :
    m7hbbr_07a_odBoxOk 6
      ⟨551, 553, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_64 :
    m7hbbr_07a_odBoxOk 6
      ⟨553, 555, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_65 :
    m7hbbr_07a_odBoxOk 6
      ⟨555, 557, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_66 :
    m7hbbr_07a_odBoxOk 6
      ⟨557, 559, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_67 :
    m7hbbr_07a_odBoxOk 6
      ⟨559, 561, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_68 :
    m7hbbr_07a_odBoxOk 6
      ⟨561, 563, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_69 :
    m7hbbr_07a_odBoxOk 6
      ⟨563, 565, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_70 :
    m7hbbr_07a_odBoxOk 6
      ⟨565, 567, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_71 :
    m7hbbr_07a_odBoxOk 6
      ⟨567, 569, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_72 :
    m7hbbr_07a_odBoxOk 6
      ⟨569, 571, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_73 :
    m7hbbr_07a_odBoxOk 6
      ⟨571, 573, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_74 :
    m7hbbr_07a_odBoxOk 6
      ⟨573, 575, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_75 :
    m7hbbr_07a_odBoxOk 6
      ⟨575, 577, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_76 :
    m7hbbr_07a_odBoxOk 6
      ⟨577, 579, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_77 :
    m7hbbr_07a_odBoxOk 6
      ⟨579, 581, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_78 :
    m7hbbr_07a_odBoxOk 6
      ⟨581, 583, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_79 :
    m7hbbr_07a_odBoxOk 6
      ⟨583, 585, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_80 :
    m7hbbr_07a_odBoxOk 6
      ⟨585, 587, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_81 :
    m7hbbr_07a_odBoxOk 6
      ⟨587, 589, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_82 :
    m7hbbr_07a_odBoxOk 6
      ⟨589, 591, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_83 :
    m7hbbr_07a_odBoxOk 6
      ⟨591, 593, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_84 :
    m7hbbr_07a_odBoxOk 6
      ⟨593, 595, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_85 :
    m7hbbr_07a_odBoxOk 6
      ⟨595, 597, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_86 :
    m7hbbr_07a_odBoxOk 6
      ⟨597, 599, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_87 :
    m7hbbr_07a_odBoxOk 6
      ⟨599, 601, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_88 :
    m7hbbr_07a_odBoxOk 6
      ⟨601, 603, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_89 :
    m7hbbr_07a_odBoxOk 6
      ⟨603, 605, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_90 :
    m7hbbr_07a_odBoxOk 6
      ⟨605, 607, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_91 :
    m7hbbr_07a_odBoxOk 6
      ⟨607, 609, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_92 :
    m7hbbr_07a_odBoxOk 6
      ⟨609, 613, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_93 :
    m7hbbr_07a_odBoxOk 6
      ⟨613, 617, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_94 :
    m7hbbr_07a_odBoxOk 6
      ⟨617, 621, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_95 :
    m7hbbr_07a_odBoxOk 6
      ⟨621, 625, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_96 :
    m7hbbr_07a_odBoxOk 6
      ⟨625, 629, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_97 :
    m7hbbr_07a_odBoxOk 6
      ⟨629, 633, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_98 :
    m7hbbr_07a_odBoxOk 6
      ⟨633, 637, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_99 :
    m7hbbr_07a_odBoxOk 6
      ⟨637, 641, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_100 :
    m7hbbr_07a_odBoxOk 6
      ⟨641, 645, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_101 :
    m7hbbr_07a_odBoxOk 6
      ⟨645, 649, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_102 :
    m7hbbr_07a_odBoxOk 6
      ⟨649, 653, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_103 :
    m7hbbr_07a_odBoxOk 6
      ⟨653, 657, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_104 :
    m7hbbr_07a_odBoxOk 6
      ⟨657, 661, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_105 :
    m7hbbr_07a_odBoxOk 6
      ⟨661, 665, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_106 :
    m7hbbr_07a_odBoxOk 6
      ⟨665, 669, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_107 :
    m7hbbr_07a_odBoxOk 6
      ⟨669, 673, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_108 :
    m7hbbr_07a_odBoxOk 6
      ⟨673, 677, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_109 :
    m7hbbr_07a_odBoxOk 6
      ⟨677, 681, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_110 :
    m7hbbr_07a_odBoxOk 6
      ⟨681, 689, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_111 :
    m7hbbr_07a_odBoxOk 6
      ⟨689, 697, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_112 :
    m7hbbr_07a_odBoxOk 6
      ⟨697, 705, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_113 :
    m7hbbr_07a_odBoxOk 6
      ⟨705, 713, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_114 :
    m7hbbr_07a_odBoxOk 6
      ⟨713, 721, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_115 :
    m7hbbr_07a_odBoxOk 6
      ⟨721, 729, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_116 :
    m7hbbr_07a_odBoxOk 6
      ⟨729, 737, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_117 :
    m7hbbr_07a_odBoxOk 6
      ⟨737, 745, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_118 :
    m7hbbr_07a_odBoxOk 6
      ⟨745, 753, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_119 :
    m7hbbr_07a_odBoxOk 6
      ⟨753, 761, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_120 :
    m7hbbr_07a_odBoxOk 6
      ⟨761, 769, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_121 :
    m7hbbr_07a_odBoxOk 6
      ⟨769, 777, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_122 :
    m7hbbr_07a_odBoxOk 6
      ⟨777, 785, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_123 :
    m7hbbr_07a_odBoxOk 6
      ⟨785, 793, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_124 :
    m7hbbr_07a_odBoxOk 6
      ⟨793, 801, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_125 :
    m7hbbr_07a_odBoxOk 6
      ⟨801, 817, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_126 :
    m7hbbr_07a_odBoxOk 6
      ⟨817, 833, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_127 :
    m7hbbr_07a_odBoxOk 6
      ⟨833, 849, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_128 :
    m7hbbr_07a_odBoxOk 6
      ⟨849, 865, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_129 :
    m7hbbr_07a_odBoxOk 6
      ⟨865, 881, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_130 :
    m7hbbr_07a_odBoxOk 6
      ⟨881, 897, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_131 :
    m7hbbr_07a_odBoxOk 6
      ⟨897, 913, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_132 :
    m7hbbr_07a_odBoxOk 6
      ⟨913, 929, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_133 :
    m7hbbr_07a_odBoxOk 6
      ⟨929, 945, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_134 :
    m7hbbr_07a_odBoxOk 6
      ⟨945, 961, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_135 :
    m7hbbr_07a_odBoxOk 6
      ⟨961, 977, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_136 :
    m7hbbr_07a_odBoxOk 6
      ⟨977, 993, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_137 :
    m7hbbr_07a_odBoxOk 6
      ⟨993, 1009, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_138 :
    m7hbbr_07a_odBoxOk 6
      ⟨1009, 1025, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_139 :
    m7hbbr_07a_odBoxOk 6
      ⟨1025, 1057, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_140 :
    m7hbbr_07a_odBoxOk 6
      ⟨1057, 1089, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_141 :
    m7hbbr_07a_odBoxOk 6
      ⟨1089, 1121, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_142 :
    m7hbbr_07a_odBoxOk 6
      ⟨1121, 1153, 64, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_143 :
    m7hbbr_07a_odBoxOk 6
      ⟨1153, 1185, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_144 :
    m7hbbr_07a_odBoxOk 6
      ⟨1185, 1217, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_145 :
    m7hbbr_07a_odBoxOk 6
      ⟨1217, 1249, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_146 :
    m7hbbr_07a_odBoxOk 6
      ⟨1249, 1281, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_147 :
    m7hbbr_07a_odBoxOk 6
      ⟨1281, 1313, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_148 :
    m7hbbr_07a_odBoxOk 6
      ⟨1313, 1345, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_149 :
    m7hbbr_07a_odBoxOk 6
      ⟨1345, 1377, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_150 :
    m7hbbr_07a_odBoxOk 6
      ⟨1377, 1409, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_151 :
    m7hbbr_07a_odBoxOk 6
      ⟨1409, 1441, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_152 :
    m7hbbr_07a_odBoxOk 6
      ⟨1441, 1473, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_153 :
    m7hbbr_07a_odBoxOk 6
      ⟨1473, 1537, 64, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_154 :
    m7hbbr_07a_odBoxOk 6
      ⟨1537, 1601, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_155 :
    m7hbbr_07a_odBoxOk 6
      ⟨1601, 1665, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_156 :
    m7hbbr_07a_odBoxOk 6
      ⟨1665, 1729, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_157 :
    m7hbbr_07a_odBoxOk 6
      ⟨1729, 1793, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_158 :
    m7hbbr_07a_odBoxOk 6
      ⟨1793, 1857, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_159 :
    m7hbbr_07a_odBoxOk 6
      ⟨1857, 1921, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_160 :
    m7hbbr_07a_odBoxOk 6
      ⟨1921, 1985, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_161 :
    m7hbbr_07a_odBoxOk 6
      ⟨1985, 2049, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_162 :
    m7hbbr_07a_odBoxOk 6
      ⟨2049, 2113, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_163 :
    m7hbbr_07a_odBoxOk 6
      ⟨2113, 2177, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_164 :
    m7hbbr_07a_odBoxOk 6
      ⟨2177, 2241, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_165 :
    m7hbbr_07a_odBoxOk 6
      ⟨2241, 2305, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_166 :
    m7hbbr_07a_odBoxOk 6
      ⟨2305, 2369, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_167 :
    m7hbbr_07a_odBoxOk 6
      ⟨2369, 2497, 64, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_168 :
    m7hbbr_07a_odBoxOk 6
      ⟨2497, 2625, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_169 :
    m7hbbr_07a_odBoxOk 6
      ⟨2625, 2753, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_170 :
    m7hbbr_07a_odBoxOk 6
      ⟨2753, 2881, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_171 :
    m7hbbr_07a_odBoxOk 6
      ⟨5762, 5953, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_172 :
    m7hbbr_07a_odBoxOk 6
      ⟨5953, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07a_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07a_pPos m7hbbr_07a_pNeg m7hbbr_07a_pPosCol m7hbbr_07a_pNegCol
      16456 16468 44115 44160 32000 6
      48 1
      545 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07a_pPos m7hbbr_07a_pNeg m7hbbr_07a_pPosCol m7hbbr_07a_pNegCol
      16456 16468 44115 44160 32000 6
      48 1
      7 1 (m7hbbr_07a_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_59 <|
  hr
private theorem m7hbbr_07a_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07a_pPos m7hbbr_07a_pNeg m7hbbr_07a_pPosCol m7hbbr_07a_pNegCol
      16456 16468 44115 44160 32000 6
      48 1
      761 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07a_pPos m7hbbr_07a_pNeg m7hbbr_07a_pPosCol m7hbbr_07a_pNegCol
      16456 16468 44115 44160 32000 6
      48 1
      545 64 (m7hbbr_07a_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_119 <|
  hr
private theorem m7hbbr_07a_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07a_pPos m7hbbr_07a_pNeg m7hbbr_07a_pPosCol m7hbbr_07a_pNegCol
      16456 16468 44115 44160 32000 6
      48 1
      761 64 m7hbbr_07a_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07a_od6_172 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hbbr_07a_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07a_pPos m7hbbr_07a_pNeg m7hbbr_07a_pPosCol m7hbbr_07a_pNegCol
      16456 16468 44115 44160 32000 6
      48 1
      7 1 m7hbbr_07a_od6_boxes = true :=
  m7hbbr_07a_od6_ok_s0 <|
  m7hbbr_07a_od6_ok_s1 <|
  m7hbbr_07a_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
