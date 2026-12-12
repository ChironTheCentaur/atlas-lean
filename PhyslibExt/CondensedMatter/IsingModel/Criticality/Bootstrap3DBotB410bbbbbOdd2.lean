/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbbCore

/-!
# Mixed Odd Chunk 2 for `[0.51805,0.5184]x[1.374375,1.375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b4_10bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10bbbbb_od2_0 :
    b4_10bbbbb_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_1 :
    b4_10bbbbb_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_2 :
    b4_10bbbbb_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_3 :
    b4_10bbbbb_odBoxOk 2
      ⟨51, 52, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_4 :
    b4_10bbbbb_odBoxOk 2
      ⟨52, 53, 16, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_5 :
    b4_10bbbbb_odBoxOk 2
      ⟨106, 107, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_6 :
    b4_10bbbbb_odBoxOk 2
      ⟨107, 108, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_7 :
    b4_10bbbbb_odBoxOk 2
      ⟨108, 109, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_8 :
    b4_10bbbbb_odBoxOk 2
      ⟨109, 110, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_9 :
    b4_10bbbbb_odBoxOk 2
      ⟨110, 111, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_10 :
    b4_10bbbbb_odBoxOk 2
      ⟨222, 223, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_11 :
    b4_10bbbbb_odBoxOk 2
      ⟨223, 224, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_12 :
    b4_10bbbbb_odBoxOk 2
      ⟨224, 225, 64, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_13 :
    b4_10bbbbb_odBoxOk 2
      ⟨450, 451, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_14 :
    b4_10bbbbb_odBoxOk 2
      ⟨451, 452, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_15 :
    b4_10bbbbb_odBoxOk 2
      ⟨452, 453, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_16 :
    b4_10bbbbb_odBoxOk 2
      ⟨453, 454, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_17 :
    b4_10bbbbb_odBoxOk 2
      ⟨454, 455, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_18 :
    b4_10bbbbb_odBoxOk 2
      ⟨455, 456, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_19 :
    b4_10bbbbb_odBoxOk 2
      ⟨456, 457, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_20 :
    b4_10bbbbb_odBoxOk 2
      ⟨457, 458, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_21 :
    b4_10bbbbb_odBoxOk 2
      ⟨458, 459, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_22 :
    b4_10bbbbb_odBoxOk 2
      ⟨459, 460, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_23 :
    b4_10bbbbb_odBoxOk 2
      ⟨460, 461, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_24 :
    b4_10bbbbb_odBoxOk 2
      ⟨461, 462, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_25 :
    b4_10bbbbb_odBoxOk 2
      ⟨462, 463, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_26 :
    b4_10bbbbb_odBoxOk 2
      ⟨463, 464, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_27 :
    b4_10bbbbb_odBoxOk 2
      ⟨464, 465, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_28 :
    b4_10bbbbb_odBoxOk 2
      ⟨465, 466, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_29 :
    b4_10bbbbb_odBoxOk 2
      ⟨466, 467, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_30 :
    b4_10bbbbb_odBoxOk 2
      ⟨467, 469, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_31 :
    b4_10bbbbb_odBoxOk 2
      ⟨469, 471, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_32 :
    b4_10bbbbb_odBoxOk 2
      ⟨471, 473, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_33 :
    b4_10bbbbb_odBoxOk 2
      ⟨473, 475, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_34 :
    b4_10bbbbb_odBoxOk 2
      ⟨475, 477, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_35 :
    b4_10bbbbb_odBoxOk 2
      ⟨477, 479, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_36 :
    b4_10bbbbb_odBoxOk 2
      ⟨479, 481, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_37 :
    b4_10bbbbb_odBoxOk 2
      ⟨481, 483, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_38 :
    b4_10bbbbb_odBoxOk 2
      ⟨483, 485, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_39 :
    b4_10bbbbb_odBoxOk 2
      ⟨485, 487, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_40 :
    b4_10bbbbb_odBoxOk 2
      ⟨487, 489, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_41 :
    b4_10bbbbb_odBoxOk 2
      ⟨489, 491, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_42 :
    b4_10bbbbb_odBoxOk 2
      ⟨491, 493, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_43 :
    b4_10bbbbb_odBoxOk 2
      ⟨493, 495, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_44 :
    b4_10bbbbb_odBoxOk 2
      ⟨495, 497, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_45 :
    b4_10bbbbb_odBoxOk 2
      ⟨497, 499, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_46 :
    b4_10bbbbb_odBoxOk 2
      ⟨499, 501, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_47 :
    b4_10bbbbb_odBoxOk 2
      ⟨501, 503, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_48 :
    b4_10bbbbb_odBoxOk 2
      ⟨503, 505, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_49 :
    b4_10bbbbb_odBoxOk 2
      ⟨505, 507, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_50 :
    b4_10bbbbb_odBoxOk 2
      ⟨507, 509, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_51 :
    b4_10bbbbb_odBoxOk 2
      ⟨509, 511, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_52 :
    b4_10bbbbb_odBoxOk 2
      ⟨511, 513, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_53 :
    b4_10bbbbb_odBoxOk 2
      ⟨513, 515, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_54 :
    b4_10bbbbb_odBoxOk 2
      ⟨515, 517, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_55 :
    b4_10bbbbb_odBoxOk 2
      ⟨517, 519, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_56 :
    b4_10bbbbb_odBoxOk 2
      ⟨519, 521, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_57 :
    b4_10bbbbb_odBoxOk 2
      ⟨521, 523, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_58 :
    b4_10bbbbb_odBoxOk 2
      ⟨523, 525, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_59 :
    b4_10bbbbb_odBoxOk 2
      ⟨525, 527, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_60 :
    b4_10bbbbb_odBoxOk 2
      ⟨527, 529, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_61 :
    b4_10bbbbb_odBoxOk 2
      ⟨529, 531, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_62 :
    b4_10bbbbb_odBoxOk 2
      ⟨531, 533, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_63 :
    b4_10bbbbb_odBoxOk 2
      ⟨533, 535, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_64 :
    b4_10bbbbb_odBoxOk 2
      ⟨535, 537, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_65 :
    b4_10bbbbb_odBoxOk 2
      ⟨537, 539, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_66 :
    b4_10bbbbb_odBoxOk 2
      ⟨539, 541, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_67 :
    b4_10bbbbb_odBoxOk 2
      ⟨541, 543, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_68 :
    b4_10bbbbb_odBoxOk 2
      ⟨543, 545, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_69 :
    b4_10bbbbb_odBoxOk 2
      ⟨545, 547, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_70 :
    b4_10bbbbb_odBoxOk 2
      ⟨547, 549, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_71 :
    b4_10bbbbb_odBoxOk 2
      ⟨549, 551, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_72 :
    b4_10bbbbb_odBoxOk 2
      ⟨551, 553, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_73 :
    b4_10bbbbb_odBoxOk 2
      ⟨553, 555, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_74 :
    b4_10bbbbb_odBoxOk 2
      ⟨555, 557, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_75 :
    b4_10bbbbb_odBoxOk 2
      ⟨557, 559, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_76 :
    b4_10bbbbb_odBoxOk 2
      ⟨559, 561, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_77 :
    b4_10bbbbb_odBoxOk 2
      ⟨561, 563, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_78 :
    b4_10bbbbb_odBoxOk 2
      ⟨563, 565, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_79 :
    b4_10bbbbb_odBoxOk 2
      ⟨565, 567, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_80 :
    b4_10bbbbb_odBoxOk 2
      ⟨567, 569, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_81 :
    b4_10bbbbb_odBoxOk 2
      ⟨569, 571, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_82 :
    b4_10bbbbb_odBoxOk 2
      ⟨571, 573, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_83 :
    b4_10bbbbb_odBoxOk 2
      ⟨573, 575, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_84 :
    b4_10bbbbb_odBoxOk 2
      ⟨575, 577, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_85 :
    b4_10bbbbb_odBoxOk 2
      ⟨577, 579, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_86 :
    b4_10bbbbb_odBoxOk 2
      ⟨579, 581, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_87 :
    b4_10bbbbb_odBoxOk 2
      ⟨581, 583, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_88 :
    b4_10bbbbb_odBoxOk 2
      ⟨583, 585, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_89 :
    b4_10bbbbb_odBoxOk 2
      ⟨585, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_90 :
    b4_10bbbbb_odBoxOk 2
      ⟨589, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_91 :
    b4_10bbbbb_odBoxOk 2
      ⟨593, 597, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_92 :
    b4_10bbbbb_odBoxOk 2
      ⟨597, 601, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_93 :
    b4_10bbbbb_odBoxOk 2
      ⟨601, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_94 :
    b4_10bbbbb_odBoxOk 2
      ⟨605, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_95 :
    b4_10bbbbb_odBoxOk 2
      ⟨609, 613, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_96 :
    b4_10bbbbb_odBoxOk 2
      ⟨613, 617, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_97 :
    b4_10bbbbb_odBoxOk 2
      ⟨617, 621, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_98 :
    b4_10bbbbb_odBoxOk 2
      ⟨621, 625, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_99 :
    b4_10bbbbb_odBoxOk 2
      ⟨625, 629, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_100 :
    b4_10bbbbb_odBoxOk 2
      ⟨629, 633, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_101 :
    b4_10bbbbb_odBoxOk 2
      ⟨633, 637, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_102 :
    b4_10bbbbb_odBoxOk 2
      ⟨637, 641, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_103 :
    b4_10bbbbb_odBoxOk 2
      ⟨641, 645, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_104 :
    b4_10bbbbb_odBoxOk 2
      ⟨645, 649, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_105 :
    b4_10bbbbb_odBoxOk 2
      ⟨649, 653, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_106 :
    b4_10bbbbb_odBoxOk 2
      ⟨653, 657, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_107 :
    b4_10bbbbb_odBoxOk 2
      ⟨657, 661, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_108 :
    b4_10bbbbb_odBoxOk 2
      ⟨661, 665, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_109 :
    b4_10bbbbb_odBoxOk 2
      ⟨665, 669, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_110 :
    b4_10bbbbb_odBoxOk 2
      ⟨669, 673, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_111 :
    b4_10bbbbb_odBoxOk 2
      ⟨673, 677, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_112 :
    b4_10bbbbb_odBoxOk 2
      ⟨677, 681, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_113 :
    b4_10bbbbb_odBoxOk 2
      ⟨681, 689, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_114 :
    b4_10bbbbb_odBoxOk 2
      ⟨689, 697, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_115 :
    b4_10bbbbb_odBoxOk 2
      ⟨697, 705, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_116 :
    b4_10bbbbb_odBoxOk 2
      ⟨705, 713, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_117 :
    b4_10bbbbb_odBoxOk 2
      ⟨713, 721, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_118 :
    b4_10bbbbb_odBoxOk 2
      ⟨721, 729, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_119 :
    b4_10bbbbb_odBoxOk 2
      ⟨729, 737, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_120 :
    b4_10bbbbb_odBoxOk 2
      ⟨737, 745, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_121 :
    b4_10bbbbb_odBoxOk 2
      ⟨745, 753, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_122 :
    b4_10bbbbb_odBoxOk 2
      ⟨753, 761, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_123 :
    b4_10bbbbb_odBoxOk 2
      ⟨761, 769, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_124 :
    b4_10bbbbb_odBoxOk 2
      ⟨769, 777, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_125 :
    b4_10bbbbb_odBoxOk 2
      ⟨777, 785, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_126 :
    b4_10bbbbb_odBoxOk 2
      ⟨785, 793, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_127 :
    b4_10bbbbb_odBoxOk 2
      ⟨793, 801, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_128 :
    b4_10bbbbb_odBoxOk 2
      ⟨801, 809, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_129 :
    b4_10bbbbb_odBoxOk 2
      ⟨809, 817, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_130 :
    b4_10bbbbb_odBoxOk 2
      ⟨817, 825, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_131 :
    b4_10bbbbb_odBoxOk 2
      ⟨825, 833, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_132 :
    b4_10bbbbb_odBoxOk 2
      ⟨833, 837, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_133 :
    b4_10bbbbb_odBoxOk 2
      ⟨837, 841, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_134 :
    b4_10bbbbb_odBoxOk 2
      ⟨841, 845, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_135 :
    b4_10bbbbb_odBoxOk 2
      ⟨845, 849, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_136 :
    b4_10bbbbb_odBoxOk 2
      ⟨849, 853, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_137 :
    b4_10bbbbb_odBoxOk 2
      ⟨853, 857, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_138 :
    b4_10bbbbb_odBoxOk 2
      ⟨857, 861, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_139 :
    b4_10bbbbb_odBoxOk 2
      ⟨861, 865, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_140 :
    b4_10bbbbb_odBoxOk 2
      ⟨865, 869, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_141 :
    b4_10bbbbb_odBoxOk 2
      ⟨869, 873, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_142 :
    b4_10bbbbb_odBoxOk 2
      ⟨873, 877, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_143 :
    b4_10bbbbb_odBoxOk 2
      ⟨877, 881, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_144 :
    b4_10bbbbb_odBoxOk 2
      ⟨881, 885, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_145 :
    b4_10bbbbb_odBoxOk 2
      ⟨885, 889, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_146 :
    b4_10bbbbb_odBoxOk 2
      ⟨889, 893, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_147 :
    b4_10bbbbb_odBoxOk 2
      ⟨893, 897, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_148 :
    b4_10bbbbb_odBoxOk 2
      ⟨897, 901, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_149 :
    b4_10bbbbb_odBoxOk 2
      ⟨901, 905, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_150 :
    b4_10bbbbb_odBoxOk 2
      ⟨905, 909, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_151 :
    b4_10bbbbb_odBoxOk 2
      ⟨909, 913, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_152 :
    b4_10bbbbb_odBoxOk 2
      ⟨913, 917, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_153 :
    b4_10bbbbb_odBoxOk 2
      ⟨917, 921, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_154 :
    b4_10bbbbb_odBoxOk 2
      ⟨921, 925, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_155 :
    b4_10bbbbb_odBoxOk 2
      ⟨925, 929, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_156 :
    b4_10bbbbb_odBoxOk 2
      ⟨929, 933, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_157 :
    b4_10bbbbb_odBoxOk 2
      ⟨933, 937, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_158 :
    b4_10bbbbb_odBoxOk 2
      ⟨937, 941, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_159 :
    b4_10bbbbb_odBoxOk 2
      ⟨941, 945, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_160 :
    b4_10bbbbb_odBoxOk 2
      ⟨945, 949, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_161 :
    b4_10bbbbb_odBoxOk 2
      ⟨949, 953, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_162 :
    b4_10bbbbb_odBoxOk 2
      ⟨953, 957, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_163 :
    b4_10bbbbb_odBoxOk 2
      ⟨957, 961, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_164 :
    b4_10bbbbb_odBoxOk 2
      ⟨961, 965, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_165 :
    b4_10bbbbb_odBoxOk 2
      ⟨965, 969, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_166 :
    b4_10bbbbb_odBoxOk 2
      ⟨969, 973, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_167 :
    b4_10bbbbb_odBoxOk 2
      ⟨973, 977, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_168 :
    b4_10bbbbb_odBoxOk 2
      ⟨977, 981, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_169 :
    b4_10bbbbb_odBoxOk 2
      ⟨981, 989, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_170 :
    b4_10bbbbb_odBoxOk 2
      ⟨989, 997, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_171 :
    b4_10bbbbb_odBoxOk 2
      ⟨997, 1005, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_172 :
    b4_10bbbbb_odBoxOk 2
      ⟨1005, 1013, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_173 :
    b4_10bbbbb_odBoxOk 2
      ⟨1013, 1021, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_174 :
    b4_10bbbbb_odBoxOk 2
      ⟨1021, 1029, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_175 :
    b4_10bbbbb_odBoxOk 2
      ⟨1029, 1037, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_176 :
    b4_10bbbbb_odBoxOk 2
      ⟨1037, 1045, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_177 :
    b4_10bbbbb_odBoxOk 2
      ⟨1045, 1053, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_178 :
    b4_10bbbbb_odBoxOk 2
      ⟨1053, 1061, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_179 :
    b4_10bbbbb_odBoxOk 2
      ⟨1061, 1069, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_180 :
    b4_10bbbbb_odBoxOk 2
      ⟨1069, 1077, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_181 :
    b4_10bbbbb_odBoxOk 2
      ⟨1077, 1085, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_182 :
    b4_10bbbbb_odBoxOk 2
      ⟨1085, 1093, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_183 :
    b4_10bbbbb_odBoxOk 2
      ⟨1093, 1101, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_184 :
    b4_10bbbbb_odBoxOk 2
      ⟨1101, 1109, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_185 :
    b4_10bbbbb_odBoxOk 2
      ⟨1109, 1117, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_186 :
    b4_10bbbbb_odBoxOk 2
      ⟨1117, 1125, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_187 :
    b4_10bbbbb_odBoxOk 2
      ⟨1125, 1141, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_188 :
    b4_10bbbbb_odBoxOk 2
      ⟨1141, 1157, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_189 :
    b4_10bbbbb_odBoxOk 2
      ⟨1157, 1173, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_190 :
    b4_10bbbbb_odBoxOk 2
      ⟨1173, 1189, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_191 :
    b4_10bbbbb_odBoxOk 2
      ⟨1189, 1205, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_192 :
    b4_10bbbbb_odBoxOk 2
      ⟨1205, 1221, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_193 :
    b4_10bbbbb_odBoxOk 2
      ⟨1221, 1237, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_194 :
    b4_10bbbbb_odBoxOk 2
      ⟨1237, 1253, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_195 :
    b4_10bbbbb_odBoxOk 2
      ⟨1253, 1269, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_196 :
    b4_10bbbbb_odBoxOk 2
      ⟨1269, 1285, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_197 :
    b4_10bbbbb_odBoxOk 2
      ⟨1285, 1301, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_198 :
    b4_10bbbbb_odBoxOk 2
      ⟨1301, 1317, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_199 :
    b4_10bbbbb_odBoxOk 2
      ⟨1317, 1333, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_200 :
    b4_10bbbbb_odBoxOk 2
      ⟨1333, 1349, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_201 :
    b4_10bbbbb_odBoxOk 2
      ⟨1349, 1365, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_202 :
    b4_10bbbbb_odBoxOk 2
      ⟨1365, 1381, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_203 :
    b4_10bbbbb_odBoxOk 2
      ⟨1381, 1397, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_204 :
    b4_10bbbbb_odBoxOk 2
      ⟨1397, 1429, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_205 :
    b4_10bbbbb_odBoxOk 2
      ⟨1429, 1461, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_206 :
    b4_10bbbbb_odBoxOk 2
      ⟨1461, 1493, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_207 :
    b4_10bbbbb_odBoxOk 2
      ⟨1493, 1525, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_208 :
    b4_10bbbbb_odBoxOk 2
      ⟨1525, 1557, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_209 :
    b4_10bbbbb_odBoxOk 2
      ⟨1557, 1589, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_210 :
    b4_10bbbbb_odBoxOk 2
      ⟨1589, 1621, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_211 :
    b4_10bbbbb_odBoxOk 2
      ⟨1621, 1653, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_212 :
    b4_10bbbbb_odBoxOk 2
      ⟨1653, 1685, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_213 :
    b4_10bbbbb_odBoxOk 2
      ⟨1685, 1717, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_214 :
    b4_10bbbbb_odBoxOk 2
      ⟨1717, 1749, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_215 :
    b4_10bbbbb_odBoxOk 2
      ⟨1749, 1781, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_216 :
    b4_10bbbbb_odBoxOk 2
      ⟨1781, 1813, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_217 :
    b4_10bbbbb_odBoxOk 2
      ⟨1813, 1845, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_218 :
    b4_10bbbbb_odBoxOk 2
      ⟨1845, 1877, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_219 :
    b4_10bbbbb_odBoxOk 2
      ⟨1877, 1909, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_220 :
    b4_10bbbbb_odBoxOk 2
      ⟨1909, 1941, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_221 :
    b4_10bbbbb_odBoxOk 2
      ⟨1941, 1973, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_222 :
    b4_10bbbbb_odBoxOk 2
      ⟨1973, 2037, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_223 :
    b4_10bbbbb_odBoxOk 2
      ⟨2037, 2101, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_224 :
    b4_10bbbbb_odBoxOk 2
      ⟨2101, 2165, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_225 :
    b4_10bbbbb_odBoxOk 2
      ⟨2165, 2229, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_226 :
    b4_10bbbbb_odBoxOk 2
      ⟨2229, 2293, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_227 :
    b4_10bbbbb_odBoxOk 2
      ⟨2293, 2357, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_228 :
    b4_10bbbbb_odBoxOk 2
      ⟨2357, 2421, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_229 :
    b4_10bbbbb_odBoxOk 2
      ⟨2421, 2485, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_230 :
    b4_10bbbbb_odBoxOk 2
      ⟨2485, 2549, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_231 :
    b4_10bbbbb_odBoxOk 2
      ⟨2549, 2613, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_232 :
    b4_10bbbbb_odBoxOk 2
      ⟨2613, 2677, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_233 :
    b4_10bbbbb_odBoxOk 2
      ⟨2677, 2741, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_234 :
    b4_10bbbbb_odBoxOk 2
      ⟨2741, 2805, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_235 :
    b4_10bbbbb_odBoxOk 2
      ⟨2805, 2869, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_236 :
    b4_10bbbbb_odBoxOk 2
      ⟨2869, 2933, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_237 :
    b4_10bbbbb_odBoxOk 2
      ⟨2933, 2997, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_238 :
    b4_10bbbbb_odBoxOk 2
      ⟨2997, 3061, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_239 :
    b4_10bbbbb_odBoxOk 2
      ⟨3061, 3189, 128, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_240 :
    b4_10bbbbb_odBoxOk 2
      ⟨3189, 3317, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_241 :
    b4_10bbbbb_odBoxOk 2
      ⟨3317, 3445, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_242 :
    b4_10bbbbb_odBoxOk 2
      ⟨3445, 3573, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_243 :
    b4_10bbbbb_odBoxOk 2
      ⟨3573, 3701, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_244 :
    b4_10bbbbb_odBoxOk 2
      ⟨3701, 3829, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_245 :
    b4_10bbbbb_odBoxOk 2
      ⟨3829, 3957, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_246 :
    b4_10bbbbb_odBoxOk 2
      ⟨3957, 4085, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_247 :
    b4_10bbbbb_odBoxOk 2
      ⟨4085, 4213, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_248 :
    b4_10bbbbb_odBoxOk 2
      ⟨4213, 4341, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_249 :
    b4_10bbbbb_odBoxOk 2
      ⟨4341, 4469, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_250 :
    b4_10bbbbb_odBoxOk 2
      ⟨4469, 4597, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_251 :
    b4_10bbbbb_odBoxOk 2
      ⟨4597, 4725, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_252 :
    b4_10bbbbb_odBoxOk 2
      ⟨4725, 4853, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_253 :
    b4_10bbbbb_odBoxOk 2
      ⟨4853, 4981, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_254 :
    b4_10bbbbb_odBoxOk 2
      ⟨4981, 5109, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_255 :
    b4_10bbbbb_odBoxOk 2
      ⟨5109, 5365, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_256 :
    b4_10bbbbb_odBoxOk 2
      ⟨5365, 5621, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_257 :
    b4_10bbbbb_odBoxOk 2
      ⟨5621, 5877, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_258 :
    b4_10bbbbb_odBoxOk 2
      ⟨5877, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 2
      48 1
      527 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 2
      48 1
      3 1 (b4_10bbbbb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_59 <|
  hr
private theorem b4_10bbbbb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 2
      48 1
      737 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 2
      48 1
      527 128 (b4_10bbbbb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_119 <|
  hr
private theorem b4_10bbbbb_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 2
      48 1
      1069 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 2
      48 1
      737 128 (b4_10bbbbb_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_179 <|
  hr
private theorem b4_10bbbbb_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 2
      48 1
      3189 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 2
      48 1
      1069 128 (b4_10bbbbb_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_239 <|
  hr
private theorem b4_10bbbbb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 2
      48 1
      3189 128 b4_10bbbbb_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od2_258 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_10bbbbb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 2
      48 1
      3 1 b4_10bbbbb_od2_boxes = true :=
  b4_10bbbbb_od2_ok_s0 <|
  b4_10bbbbb_od2_ok_s1 <|
  b4_10bbbbb_od2_ok_s2 <|
  b4_10bbbbb_od2_ok_s3 <|
  b4_10bbbbb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
