/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0404bbaaCore

/-!
# Mixed Even Chunk 3 for `[0.51675,0.516875]x[1.39,1.39025]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m9t04_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t04_04bbaa_ev6_0 :
    m9t04_04bbaa_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_1 :
    m9t04_04bbaa_evBoxOk 6 ⟨1793, 1794, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_2 :
    m9t04_04bbaa_evBoxOk 6 ⟨1794, 1795, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_3 :
    m9t04_04bbaa_evBoxOk 6 ⟨1795, 1796, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_4 :
    m9t04_04bbaa_evBoxOk 6 ⟨898, 899, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_5 :
    m9t04_04bbaa_evBoxOk 6 ⟨899, 900, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_6 :
    m9t04_04bbaa_evBoxOk 6 ⟨900, 901, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_7 :
    m9t04_04bbaa_evBoxOk 6 ⟨901, 902, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_8 :
    m9t04_04bbaa_evBoxOk 6 ⟨902, 903, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_9 :
    m9t04_04bbaa_evBoxOk 6 ⟨903, 904, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_10 :
    m9t04_04bbaa_evBoxOk 6 ⟨452, 453, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_11 :
    m9t04_04bbaa_evBoxOk 6 ⟨453, 454, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_12 :
    m9t04_04bbaa_evBoxOk 6 ⟨454, 455, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_13 :
    m9t04_04bbaa_evBoxOk 6 ⟨455, 456, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_14 :
    m9t04_04bbaa_evBoxOk 6 ⟨456, 457, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_15 :
    m9t04_04bbaa_evBoxOk 6 ⟨457, 458, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_16 :
    m9t04_04bbaa_evBoxOk 6 ⟨458, 459, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_17 :
    m9t04_04bbaa_evBoxOk 6 ⟨459, 461, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_18 :
    m9t04_04bbaa_evBoxOk 6 ⟨461, 463, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_19 :
    m9t04_04bbaa_evBoxOk 6 ⟨463, 465, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_20 :
    m9t04_04bbaa_evBoxOk 6 ⟨465, 467, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_21 :
    m9t04_04bbaa_evBoxOk 6 ⟨467, 469, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_22 :
    m9t04_04bbaa_evBoxOk 6 ⟨469, 471, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_23 :
    m9t04_04bbaa_evBoxOk 6 ⟨471, 473, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_24 :
    m9t04_04bbaa_evBoxOk 6 ⟨473, 475, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_25 :
    m9t04_04bbaa_evBoxOk 6 ⟨475, 477, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_26 :
    m9t04_04bbaa_evBoxOk 6 ⟨477, 479, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_27 :
    m9t04_04bbaa_evBoxOk 6 ⟨479, 481, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_28 :
    m9t04_04bbaa_evBoxOk 6 ⟨481, 483, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_29 :
    m9t04_04bbaa_evBoxOk 6 ⟨483, 485, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_30 :
    m9t04_04bbaa_evBoxOk 6 ⟨485, 487, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_31 :
    m9t04_04bbaa_evBoxOk 6 ⟨487, 489, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_32 :
    m9t04_04bbaa_evBoxOk 6 ⟨489, 491, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_33 :
    m9t04_04bbaa_evBoxOk 6 ⟨491, 493, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_34 :
    m9t04_04bbaa_evBoxOk 6 ⟨493, 495, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_35 :
    m9t04_04bbaa_evBoxOk 6 ⟨495, 497, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_36 :
    m9t04_04bbaa_evBoxOk 6 ⟨497, 499, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_37 :
    m9t04_04bbaa_evBoxOk 6 ⟨499, 501, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_38 :
    m9t04_04bbaa_evBoxOk 6 ⟨501, 503, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_39 :
    m9t04_04bbaa_evBoxOk 6 ⟨503, 505, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_40 :
    m9t04_04bbaa_evBoxOk 6 ⟨505, 507, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_41 :
    m9t04_04bbaa_evBoxOk 6 ⟨507, 509, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_42 :
    m9t04_04bbaa_evBoxOk 6 ⟨509, 511, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_43 :
    m9t04_04bbaa_evBoxOk 6 ⟨511, 513, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_44 :
    m9t04_04bbaa_evBoxOk 6 ⟨513, 515, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_45 :
    m9t04_04bbaa_evBoxOk 6 ⟨515, 517, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_46 :
    m9t04_04bbaa_evBoxOk 6 ⟨517, 519, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_47 :
    m9t04_04bbaa_evBoxOk 6 ⟨519, 521, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_48 :
    m9t04_04bbaa_evBoxOk 6 ⟨521, 523, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_49 :
    m9t04_04bbaa_evBoxOk 6 ⟨523, 524, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_50 :
    m9t04_04bbaa_evBoxOk 6 ⟨524, 525, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_51 :
    m9t04_04bbaa_evBoxOk 6 ⟨525, 526, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_52 :
    m9t04_04bbaa_evBoxOk 6 ⟨526, 527, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_53 :
    m9t04_04bbaa_evBoxOk 6 ⟨527, 528, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_54 :
    m9t04_04bbaa_evBoxOk 6 ⟨528, 529, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_55 :
    m9t04_04bbaa_evBoxOk 6 ⟨529, 530, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_56 :
    m9t04_04bbaa_evBoxOk 6 ⟨530, 531, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_57 :
    m9t04_04bbaa_evBoxOk 6 ⟨531, 532, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_58 :
    m9t04_04bbaa_evBoxOk 6 ⟨532, 533, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_59 :
    m9t04_04bbaa_evBoxOk 6 ⟨533, 534, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_60 :
    m9t04_04bbaa_evBoxOk 6 ⟨534, 535, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_61 :
    m9t04_04bbaa_evBoxOk 6 ⟨535, 536, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_62 :
    m9t04_04bbaa_evBoxOk 6 ⟨536, 537, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_63 :
    m9t04_04bbaa_evBoxOk 6 ⟨537, 538, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_64 :
    m9t04_04bbaa_evBoxOk 6 ⟨538, 539, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_65 :
    m9t04_04bbaa_evBoxOk 6 ⟨539, 540, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_66 :
    m9t04_04bbaa_evBoxOk 6 ⟨540, 541, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_67 :
    m9t04_04bbaa_evBoxOk 6 ⟨541, 542, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_68 :
    m9t04_04bbaa_evBoxOk 6 ⟨542, 543, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_69 :
    m9t04_04bbaa_evBoxOk 6 ⟨543, 544, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_70 :
    m9t04_04bbaa_evBoxOk 6 ⟨544, 545, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_71 :
    m9t04_04bbaa_evBoxOk 6 ⟨545, 546, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_72 :
    m9t04_04bbaa_evBoxOk 6 ⟨546, 547, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_73 :
    m9t04_04bbaa_evBoxOk 6 ⟨547, 548, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_74 :
    m9t04_04bbaa_evBoxOk 6 ⟨548, 549, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_75 :
    m9t04_04bbaa_evBoxOk 6 ⟨549, 551, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_76 :
    m9t04_04bbaa_evBoxOk 6 ⟨551, 553, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_77 :
    m9t04_04bbaa_evBoxOk 6 ⟨553, 555, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_78 :
    m9t04_04bbaa_evBoxOk 6 ⟨555, 557, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_79 :
    m9t04_04bbaa_evBoxOk 6 ⟨557, 559, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_80 :
    m9t04_04bbaa_evBoxOk 6 ⟨559, 561, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_81 :
    m9t04_04bbaa_evBoxOk 6 ⟨561, 563, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_82 :
    m9t04_04bbaa_evBoxOk 6 ⟨563, 565, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_83 :
    m9t04_04bbaa_evBoxOk 6 ⟨565, 567, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_84 :
    m9t04_04bbaa_evBoxOk 6 ⟨567, 569, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_85 :
    m9t04_04bbaa_evBoxOk 6 ⟨569, 571, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_86 :
    m9t04_04bbaa_evBoxOk 6 ⟨571, 573, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_87 :
    m9t04_04bbaa_evBoxOk 6 ⟨573, 575, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_88 :
    m9t04_04bbaa_evBoxOk 6 ⟨575, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_89 :
    m9t04_04bbaa_evBoxOk 6 ⟨577, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_90 :
    m9t04_04bbaa_evBoxOk 6 ⟨579, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_91 :
    m9t04_04bbaa_evBoxOk 6 ⟨581, 583, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_92 :
    m9t04_04bbaa_evBoxOk 6 ⟨583, 585, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_93 :
    m9t04_04bbaa_evBoxOk 6 ⟨585, 587, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_94 :
    m9t04_04bbaa_evBoxOk 6 ⟨587, 589, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_95 :
    m9t04_04bbaa_evBoxOk 6 ⟨589, 591, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_96 :
    m9t04_04bbaa_evBoxOk 6 ⟨591, 593, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_97 :
    m9t04_04bbaa_evBoxOk 6 ⟨593, 595, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_98 :
    m9t04_04bbaa_evBoxOk 6 ⟨595, 597, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_99 :
    m9t04_04bbaa_evBoxOk 6 ⟨597, 599, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_100 :
    m9t04_04bbaa_evBoxOk 6 ⟨599, 601, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_101 :
    m9t04_04bbaa_evBoxOk 6 ⟨601, 603, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_102 :
    m9t04_04bbaa_evBoxOk 6 ⟨603, 605, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_103 :
    m9t04_04bbaa_evBoxOk 6 ⟨605, 607, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_104 :
    m9t04_04bbaa_evBoxOk 6 ⟨607, 609, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_105 :
    m9t04_04bbaa_evBoxOk 6 ⟨609, 611, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_106 :
    m9t04_04bbaa_evBoxOk 6 ⟨611, 613, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_107 :
    m9t04_04bbaa_evBoxOk 6 ⟨613, 615, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_108 :
    m9t04_04bbaa_evBoxOk 6 ⟨615, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_109 :
    m9t04_04bbaa_evBoxOk 6 ⟨617, 619, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_110 :
    m9t04_04bbaa_evBoxOk 6 ⟨619, 621, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_111 :
    m9t04_04bbaa_evBoxOk 6 ⟨621, 623, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_112 :
    m9t04_04bbaa_evBoxOk 6 ⟨623, 625, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_113 :
    m9t04_04bbaa_evBoxOk 6 ⟨625, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_114 :
    m9t04_04bbaa_evBoxOk 6 ⟨627, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_115 :
    m9t04_04bbaa_evBoxOk 6 ⟨629, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_116 :
    m9t04_04bbaa_evBoxOk 6 ⟨631, 633, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_117 :
    m9t04_04bbaa_evBoxOk 6 ⟨633, 635, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_118 :
    m9t04_04bbaa_evBoxOk 6 ⟨635, 637, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_119 :
    m9t04_04bbaa_evBoxOk 6 ⟨637, 639, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_120 :
    m9t04_04bbaa_evBoxOk 6 ⟨639, 641, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_121 :
    m9t04_04bbaa_evBoxOk 6 ⟨641, 643, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_122 :
    m9t04_04bbaa_evBoxOk 6 ⟨643, 645, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_123 :
    m9t04_04bbaa_evBoxOk 6 ⟨645, 647, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_124 :
    m9t04_04bbaa_evBoxOk 6 ⟨647, 649, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_125 :
    m9t04_04bbaa_evBoxOk 6 ⟨649, 650, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_126 :
    m9t04_04bbaa_evBoxOk 6 ⟨650, 651, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_127 :
    m9t04_04bbaa_evBoxOk 6 ⟨651, 652, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_128 :
    m9t04_04bbaa_evBoxOk 6 ⟨652, 653, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_129 :
    m9t04_04bbaa_evBoxOk 6 ⟨653, 654, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_130 :
    m9t04_04bbaa_evBoxOk 6 ⟨654, 655, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_131 :
    m9t04_04bbaa_evBoxOk 6 ⟨655, 656, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_132 :
    m9t04_04bbaa_evBoxOk 6 ⟨656, 657, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_133 :
    m9t04_04bbaa_evBoxOk 6 ⟨657, 658, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_134 :
    m9t04_04bbaa_evBoxOk 6 ⟨658, 659, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_135 :
    m9t04_04bbaa_evBoxOk 6 ⟨659, 660, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_136 :
    m9t04_04bbaa_evBoxOk 6 ⟨660, 661, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_137 :
    m9t04_04bbaa_evBoxOk 6 ⟨661, 662, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_138 :
    m9t04_04bbaa_evBoxOk 6 ⟨662, 663, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_139 :
    m9t04_04bbaa_evBoxOk 6 ⟨663, 664, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_140 :
    m9t04_04bbaa_evBoxOk 6 ⟨664, 665, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_141 :
    m9t04_04bbaa_evBoxOk 6 ⟨665, 666, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_142 :
    m9t04_04bbaa_evBoxOk 6 ⟨666, 667, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_143 :
    m9t04_04bbaa_evBoxOk 6 ⟨667, 668, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_144 :
    m9t04_04bbaa_evBoxOk 6 ⟨668, 669, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_145 :
    m9t04_04bbaa_evBoxOk 6 ⟨669, 670, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_146 :
    m9t04_04bbaa_evBoxOk 6 ⟨670, 671, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_147 :
    m9t04_04bbaa_evBoxOk 6 ⟨671, 672, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_148 :
    m9t04_04bbaa_evBoxOk 6 ⟨672, 673, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_149 :
    m9t04_04bbaa_evBoxOk 6 ⟨673, 674, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_150 :
    m9t04_04bbaa_evBoxOk 6 ⟨674, 675, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_151 :
    m9t04_04bbaa_evBoxOk 6 ⟨675, 676, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_152 :
    m9t04_04bbaa_evBoxOk 6 ⟨676, 677, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_153 :
    m9t04_04bbaa_evBoxOk 6 ⟨677, 678, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_154 :
    m9t04_04bbaa_evBoxOk 6 ⟨678, 679, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_155 :
    m9t04_04bbaa_evBoxOk 6 ⟨679, 680, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_156 :
    m9t04_04bbaa_evBoxOk 6 ⟨680, 681, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_157 :
    m9t04_04bbaa_evBoxOk 6 ⟨681, 682, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_158 :
    m9t04_04bbaa_evBoxOk 6 ⟨682, 683, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_159 :
    m9t04_04bbaa_evBoxOk 6 ⟨683, 684, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_160 :
    m9t04_04bbaa_evBoxOk 6 ⟨684, 685, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_161 :
    m9t04_04bbaa_evBoxOk 6 ⟨685, 686, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_162 :
    m9t04_04bbaa_evBoxOk 6 ⟨686, 687, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_163 :
    m9t04_04bbaa_evBoxOk 6 ⟨687, 688, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_164 :
    m9t04_04bbaa_evBoxOk 6 ⟨688, 689, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_165 :
    m9t04_04bbaa_evBoxOk 6 ⟨689, 690, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_166 :
    m9t04_04bbaa_evBoxOk 6 ⟨690, 691, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_167 :
    m9t04_04bbaa_evBoxOk 6 ⟨691, 692, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_168 :
    m9t04_04bbaa_evBoxOk 6 ⟨692, 693, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_169 :
    m9t04_04bbaa_evBoxOk 6 ⟨693, 695, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_170 :
    m9t04_04bbaa_evBoxOk 6 ⟨695, 697, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_171 :
    m9t04_04bbaa_evBoxOk 6 ⟨697, 699, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_172 :
    m9t04_04bbaa_evBoxOk 6 ⟨699, 701, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_173 :
    m9t04_04bbaa_evBoxOk 6 ⟨701, 703, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_174 :
    m9t04_04bbaa_evBoxOk 6 ⟨703, 705, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_175 :
    m9t04_04bbaa_evBoxOk 6 ⟨705, 707, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_176 :
    m9t04_04bbaa_evBoxOk 6 ⟨707, 709, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_177 :
    m9t04_04bbaa_evBoxOk 6 ⟨709, 711, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_178 :
    m9t04_04bbaa_evBoxOk 6 ⟨711, 713, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_179 :
    m9t04_04bbaa_evBoxOk 6 ⟨713, 715, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_180 :
    m9t04_04bbaa_evBoxOk 6 ⟨715, 717, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_181 :
    m9t04_04bbaa_evBoxOk 6 ⟨717, 719, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_182 :
    m9t04_04bbaa_evBoxOk 6 ⟨719, 721, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_183 :
    m9t04_04bbaa_evBoxOk 6 ⟨721, 723, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_184 :
    m9t04_04bbaa_evBoxOk 6 ⟨723, 725, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_185 :
    m9t04_04bbaa_evBoxOk 6 ⟨725, 727, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_186 :
    m9t04_04bbaa_evBoxOk 6 ⟨727, 729, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_187 :
    m9t04_04bbaa_evBoxOk 6 ⟨729, 731, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_188 :
    m9t04_04bbaa_evBoxOk 6 ⟨731, 733, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_189 :
    m9t04_04bbaa_evBoxOk 6 ⟨733, 735, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_190 :
    m9t04_04bbaa_evBoxOk 6 ⟨735, 739, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_191 :
    m9t04_04bbaa_evBoxOk 6 ⟨739, 743, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_192 :
    m9t04_04bbaa_evBoxOk 6 ⟨743, 747, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_193 :
    m9t04_04bbaa_evBoxOk 6 ⟨747, 751, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_194 :
    m9t04_04bbaa_evBoxOk 6 ⟨751, 755, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_195 :
    m9t04_04bbaa_evBoxOk 6 ⟨755, 759, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_196 :
    m9t04_04bbaa_evBoxOk 6 ⟨759, 763, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_197 :
    m9t04_04bbaa_evBoxOk 6 ⟨763, 767, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_198 :
    m9t04_04bbaa_evBoxOk 6 ⟨767, 771, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_199 :
    m9t04_04bbaa_evBoxOk 6 ⟨771, 775, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_200 :
    m9t04_04bbaa_evBoxOk 6 ⟨775, 779, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_201 :
    m9t04_04bbaa_evBoxOk 6 ⟨779, 783, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_202 :
    m9t04_04bbaa_evBoxOk 6 ⟨783, 787, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_203 :
    m9t04_04bbaa_evBoxOk 6 ⟨787, 791, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_204 :
    m9t04_04bbaa_evBoxOk 6 ⟨791, 795, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_205 :
    m9t04_04bbaa_evBoxOk 6 ⟨795, 799, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_206 :
    m9t04_04bbaa_evBoxOk 6 ⟨799, 803, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_207 :
    m9t04_04bbaa_evBoxOk 6 ⟨803, 807, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_208 :
    m9t04_04bbaa_evBoxOk 6 ⟨807, 811, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_209 :
    m9t04_04bbaa_evBoxOk 6 ⟨811, 815, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_210 :
    m9t04_04bbaa_evBoxOk 6 ⟨815, 819, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_211 :
    m9t04_04bbaa_evBoxOk 6 ⟨819, 823, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_212 :
    m9t04_04bbaa_evBoxOk 6 ⟨823, 827, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_213 :
    m9t04_04bbaa_evBoxOk 6 ⟨827, 831, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_214 :
    m9t04_04bbaa_evBoxOk 6 ⟨831, 835, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_215 :
    m9t04_04bbaa_evBoxOk 6 ⟨835, 839, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_216 :
    m9t04_04bbaa_evBoxOk 6 ⟨839, 843, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_217 :
    m9t04_04bbaa_evBoxOk 6 ⟨843, 851, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_218 :
    m9t04_04bbaa_evBoxOk 6 ⟨851, 859, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_219 :
    m9t04_04bbaa_evBoxOk 6 ⟨859, 867, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_220 :
    m9t04_04bbaa_evBoxOk 6 ⟨867, 875, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_221 :
    m9t04_04bbaa_evBoxOk 6 ⟨875, 883, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_222 :
    m9t04_04bbaa_evBoxOk 6 ⟨883, 891, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_223 :
    m9t04_04bbaa_evBoxOk 6 ⟨891, 899, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_224 :
    m9t04_04bbaa_evBoxOk 6 ⟨899, 907, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_225 :
    m9t04_04bbaa_evBoxOk 6 ⟨907, 915, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_226 :
    m9t04_04bbaa_evBoxOk 6 ⟨915, 923, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_227 :
    m9t04_04bbaa_evBoxOk 6 ⟨923, 931, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_228 :
    m9t04_04bbaa_evBoxOk 6 ⟨931, 939, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_229 :
    m9t04_04bbaa_evBoxOk 6 ⟨939, 947, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_230 :
    m9t04_04bbaa_evBoxOk 6 ⟨947, 955, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_231 :
    m9t04_04bbaa_evBoxOk 6 ⟨955, 963, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_232 :
    m9t04_04bbaa_evBoxOk 6 ⟨963, 971, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_233 :
    m9t04_04bbaa_evBoxOk 6 ⟨971, 979, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_234 :
    m9t04_04bbaa_evBoxOk 6 ⟨979, 987, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_235 :
    m9t04_04bbaa_evBoxOk 6 ⟨987, 995, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_236 :
    m9t04_04bbaa_evBoxOk 6 ⟨995, 1003, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_237 :
    m9t04_04bbaa_evBoxOk 6 ⟨1003, 1011, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_238 :
    m9t04_04bbaa_evBoxOk 6 ⟨1011, 1019, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_239 :
    m9t04_04bbaa_evBoxOk 6 ⟨1019, 1027, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_240 :
    m9t04_04bbaa_evBoxOk 6 ⟨1027, 1035, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_241 :
    m9t04_04bbaa_evBoxOk 6 ⟨1035, 1043, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_242 :
    m9t04_04bbaa_evBoxOk 6 ⟨1043, 1059, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_243 :
    m9t04_04bbaa_evBoxOk 6 ⟨1059, 1075, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_244 :
    m9t04_04bbaa_evBoxOk 6 ⟨1075, 1091, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_245 :
    m9t04_04bbaa_evBoxOk 6 ⟨1091, 1107, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_246 :
    m9t04_04bbaa_evBoxOk 6 ⟨1107, 1123, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_247 :
    m9t04_04bbaa_evBoxOk 6 ⟨1123, 1139, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_248 :
    m9t04_04bbaa_evBoxOk 6 ⟨1139, 1155, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_249 :
    m9t04_04bbaa_evBoxOk 6 ⟨1155, 1171, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_250 :
    m9t04_04bbaa_evBoxOk 6 ⟨1171, 1187, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_251 :
    m9t04_04bbaa_evBoxOk 6 ⟨1187, 1203, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_252 :
    m9t04_04bbaa_evBoxOk 6 ⟨1203, 1219, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_253 :
    m9t04_04bbaa_evBoxOk 6 ⟨1219, 1235, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_254 :
    m9t04_04bbaa_evBoxOk 6 ⟨1235, 1251, 64, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_255 :
    m9t04_04bbaa_evBoxOk 6 ⟨1251, 1267, 64, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_256 :
    m9t04_04bbaa_evBoxOk 6 ⟨1267, 1283, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_257 :
    m9t04_04bbaa_evBoxOk 6 ⟨1283, 1299, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_258 :
    m9t04_04bbaa_evBoxOk 6 ⟨1299, 1315, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_259 :
    m9t04_04bbaa_evBoxOk 6 ⟨1315, 1331, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_260 :
    m9t04_04bbaa_evBoxOk 6 ⟨1331, 1347, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_261 :
    m9t04_04bbaa_evBoxOk 6 ⟨1347, 1379, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_262 :
    m9t04_04bbaa_evBoxOk 6 ⟨1379, 1411, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_263 :
    m9t04_04bbaa_evBoxOk 6 ⟨1411, 1443, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_264 :
    m9t04_04bbaa_evBoxOk 6 ⟨1443, 1475, 64, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_265 :
    m9t04_04bbaa_evBoxOk 6 ⟨1475, 1507, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_266 :
    m9t04_04bbaa_evBoxOk 6 ⟨1507, 1539, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_267 :
    m9t04_04bbaa_evBoxOk 6 ⟨1539, 1571, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_268 :
    m9t04_04bbaa_evBoxOk 6 ⟨1571, 1603, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_269 :
    m9t04_04bbaa_evBoxOk 6 ⟨1603, 1635, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_270 :
    m9t04_04bbaa_evBoxOk 6 ⟨1635, 1667, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_271 :
    m9t04_04bbaa_evBoxOk 6 ⟨1667, 1699, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_272 :
    m9t04_04bbaa_evBoxOk 6 ⟨1699, 1731, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_273 :
    m9t04_04bbaa_evBoxOk 6 ⟨1731, 1763, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_274 :
    m9t04_04bbaa_evBoxOk 6 ⟨1763, 1795, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_275 :
    m9t04_04bbaa_evBoxOk 6 ⟨1795, 1827, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_276 :
    m9t04_04bbaa_evBoxOk 6 ⟨1827, 1859, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_277 :
    m9t04_04bbaa_evBoxOk 6 ⟨1859, 1891, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_278 :
    m9t04_04bbaa_evBoxOk 6 ⟨1891, 1923, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_279 :
    m9t04_04bbaa_evBoxOk 6 ⟨1923, 1955, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_280 :
    m9t04_04bbaa_evBoxOk 6 ⟨1955, 2019, 64, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_281 :
    m9t04_04bbaa_evBoxOk 6 ⟨2019, 2083, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_282 :
    m9t04_04bbaa_evBoxOk 6 ⟨2083, 2147, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_283 :
    m9t04_04bbaa_evBoxOk 6 ⟨2147, 2211, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_284 :
    m9t04_04bbaa_evBoxOk 6 ⟨2211, 2275, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_285 :
    m9t04_04bbaa_evBoxOk 6 ⟨2275, 2339, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_286 :
    m9t04_04bbaa_evBoxOk 6 ⟨2339, 2403, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_287 :
    m9t04_04bbaa_evBoxOk 6 ⟨2403, 2467, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_288 :
    m9t04_04bbaa_evBoxOk 6 ⟨2467, 2531, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_289 :
    m9t04_04bbaa_evBoxOk 6 ⟨2531, 2595, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_290 :
    m9t04_04bbaa_evBoxOk 6 ⟨2595, 2659, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_291 :
    m9t04_04bbaa_evBoxOk 6 ⟨2659, 2723, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_292 :
    m9t04_04bbaa_evBoxOk 6 ⟨2723, 2787, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_293 :
    m9t04_04bbaa_evBoxOk 6 ⟨2787, 2851, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_294 :
    m9t04_04bbaa_evBoxOk 6 ⟨2851, 2915, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_295 :
    m9t04_04bbaa_evBoxOk 6 ⟨2915, 2979, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_296 :
    m9t04_04bbaa_evBoxOk 6 ⟨2979, 3072, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_m11 m9t04_04bbaa_m12 m9t04_04bbaa_m22
      m9t04_04bbaa_m11Col m9t04_04bbaa_m12Col m9t04_04bbaa_m22Col
      m9t04_04bbaa_hsI m9t04_04bbaa_hσI m9t04_04bbaa_heI
      6 48 1
      534 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_m11 m9t04_04bbaa_m12 m9t04_04bbaa_m22
      m9t04_04bbaa_m11Col m9t04_04bbaa_m12Col m9t04_04bbaa_m22Col
      m9t04_04bbaa_hsI m9t04_04bbaa_hσI m9t04_04bbaa_heI
      6 48 1
      7 1 (m9t04_04bbaa_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_59 <|
  hr
private theorem m9t04_04bbaa_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_m11 m9t04_04bbaa_m12 m9t04_04bbaa_m22
      m9t04_04bbaa_m11Col m9t04_04bbaa_m12Col m9t04_04bbaa_m22Col
      m9t04_04bbaa_hsI m9t04_04bbaa_hσI m9t04_04bbaa_heI
      6 48 1
      639 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_m11 m9t04_04bbaa_m12 m9t04_04bbaa_m22
      m9t04_04bbaa_m11Col m9t04_04bbaa_m12Col m9t04_04bbaa_m22Col
      m9t04_04bbaa_hsI m9t04_04bbaa_hσI m9t04_04bbaa_heI
      6 48 1
      534 64 (m9t04_04bbaa_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_119 <|
  hr
private theorem m9t04_04bbaa_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_m11 m9t04_04bbaa_m12 m9t04_04bbaa_m22
      m9t04_04bbaa_m11Col m9t04_04bbaa_m12Col m9t04_04bbaa_m22Col
      m9t04_04bbaa_hsI m9t04_04bbaa_hσI m9t04_04bbaa_heI
      6 48 1
      715 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_m11 m9t04_04bbaa_m12 m9t04_04bbaa_m22
      m9t04_04bbaa_m11Col m9t04_04bbaa_m12Col m9t04_04bbaa_m22Col
      m9t04_04bbaa_hsI m9t04_04bbaa_hσI m9t04_04bbaa_heI
      6 48 1
      639 64 (m9t04_04bbaa_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_179 <|
  hr
private theorem m9t04_04bbaa_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_m11 m9t04_04bbaa_m12 m9t04_04bbaa_m22
      m9t04_04bbaa_m11Col m9t04_04bbaa_m12Col m9t04_04bbaa_m22Col
      m9t04_04bbaa_hsI m9t04_04bbaa_hσI m9t04_04bbaa_heI
      6 48 1
      1027 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_m11 m9t04_04bbaa_m12 m9t04_04bbaa_m22
      m9t04_04bbaa_m11Col m9t04_04bbaa_m12Col m9t04_04bbaa_m22Col
      m9t04_04bbaa_hsI m9t04_04bbaa_hσI m9t04_04bbaa_heI
      6 48 1
      715 64 (m9t04_04bbaa_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_239 <|
  hr
private theorem m9t04_04bbaa_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_m11 m9t04_04bbaa_m12 m9t04_04bbaa_m22
      m9t04_04bbaa_m11Col m9t04_04bbaa_m12Col m9t04_04bbaa_m22Col
      m9t04_04bbaa_hsI m9t04_04bbaa_hσI m9t04_04bbaa_heI
      6 48 1
      1027 64 m9t04_04bbaa_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_ev6_296 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t04_04bbaa_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_m11 m9t04_04bbaa_m12 m9t04_04bbaa_m22
      m9t04_04bbaa_m11Col m9t04_04bbaa_m12Col m9t04_04bbaa_m22Col
      m9t04_04bbaa_hsI m9t04_04bbaa_hσI m9t04_04bbaa_heI
      6 48 1
      7 1 m9t04_04bbaa_ev6_boxes = true :=
  m9t04_04bbaa_ev6_ok_s0 <|
  m9t04_04bbaa_ev6_ok_s1 <|
  m9t04_04bbaa_ev6_ok_s2 <|
  m9t04_04bbaa_ev6_ok_s3 <|
  m9t04_04bbaa_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
