/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA06bbaCore

/-!
# Mixed Even Chunk 3 for `[0.5165,0.51675]x[1.376406,1.377188]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m9aba_06bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aba_06bba_ev6_0 :
    m9aba_06bba_evBoxOk 6 ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_1 :
    m9aba_06bba_evBoxOk 6 ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_2 :
    m9aba_06bba_evBoxOk 6 ⟨449, 450, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_3 :
    m9aba_06bba_evBoxOk 6 ⟨450, 451, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_4 :
    m9aba_06bba_evBoxOk 6 ⟨451, 452, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_5 :
    m9aba_06bba_evBoxOk 6 ⟨452, 453, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_6 :
    m9aba_06bba_evBoxOk 6 ⟨453, 454, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_7 :
    m9aba_06bba_evBoxOk 6 ⟨454, 455, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_8 :
    m9aba_06bba_evBoxOk 6 ⟨455, 456, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_9 :
    m9aba_06bba_evBoxOk 6 ⟨456, 457, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_10 :
    m9aba_06bba_evBoxOk 6 ⟨457, 458, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_11 :
    m9aba_06bba_evBoxOk 6 ⟨458, 459, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_12 :
    m9aba_06bba_evBoxOk 6 ⟨459, 460, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_13 :
    m9aba_06bba_evBoxOk 6 ⟨460, 461, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_14 :
    m9aba_06bba_evBoxOk 6 ⟨461, 463, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_15 :
    m9aba_06bba_evBoxOk 6 ⟨463, 465, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_16 :
    m9aba_06bba_evBoxOk 6 ⟨465, 467, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_17 :
    m9aba_06bba_evBoxOk 6 ⟨467, 469, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_18 :
    m9aba_06bba_evBoxOk 6 ⟨469, 471, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_19 :
    m9aba_06bba_evBoxOk 6 ⟨471, 473, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_20 :
    m9aba_06bba_evBoxOk 6 ⟨473, 475, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_21 :
    m9aba_06bba_evBoxOk 6 ⟨475, 477, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_22 :
    m9aba_06bba_evBoxOk 6 ⟨477, 479, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_23 :
    m9aba_06bba_evBoxOk 6 ⟨479, 481, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_24 :
    m9aba_06bba_evBoxOk 6 ⟨481, 483, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_25 :
    m9aba_06bba_evBoxOk 6 ⟨483, 485, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_26 :
    m9aba_06bba_evBoxOk 6 ⟨485, 487, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_27 :
    m9aba_06bba_evBoxOk 6 ⟨487, 489, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_28 :
    m9aba_06bba_evBoxOk 6 ⟨489, 491, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_29 :
    m9aba_06bba_evBoxOk 6 ⟨491, 493, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_30 :
    m9aba_06bba_evBoxOk 6 ⟨493, 495, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_31 :
    m9aba_06bba_evBoxOk 6 ⟨495, 497, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_32 :
    m9aba_06bba_evBoxOk 6 ⟨497, 499, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_33 :
    m9aba_06bba_evBoxOk 6 ⟨499, 501, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_34 :
    m9aba_06bba_evBoxOk 6 ⟨501, 503, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_35 :
    m9aba_06bba_evBoxOk 6 ⟨503, 505, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_36 :
    m9aba_06bba_evBoxOk 6 ⟨505, 507, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_37 :
    m9aba_06bba_evBoxOk 6 ⟨507, 509, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_38 :
    m9aba_06bba_evBoxOk 6 ⟨509, 511, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_39 :
    m9aba_06bba_evBoxOk 6 ⟨511, 513, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_40 :
    m9aba_06bba_evBoxOk 6 ⟨513, 515, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_41 :
    m9aba_06bba_evBoxOk 6 ⟨515, 517, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_42 :
    m9aba_06bba_evBoxOk 6 ⟨517, 519, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_43 :
    m9aba_06bba_evBoxOk 6 ⟨519, 521, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_44 :
    m9aba_06bba_evBoxOk 6 ⟨521, 523, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_45 :
    m9aba_06bba_evBoxOk 6 ⟨523, 525, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_46 :
    m9aba_06bba_evBoxOk 6 ⟨525, 527, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_47 :
    m9aba_06bba_evBoxOk 6 ⟨527, 529, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_48 :
    m9aba_06bba_evBoxOk 6 ⟨529, 531, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_49 :
    m9aba_06bba_evBoxOk 6 ⟨531, 533, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_50 :
    m9aba_06bba_evBoxOk 6 ⟨533, 535, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_51 :
    m9aba_06bba_evBoxOk 6 ⟨535, 537, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_52 :
    m9aba_06bba_evBoxOk 6 ⟨537, 539, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_53 :
    m9aba_06bba_evBoxOk 6 ⟨539, 541, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_54 :
    m9aba_06bba_evBoxOk 6 ⟨541, 543, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_55 :
    m9aba_06bba_evBoxOk 6 ⟨543, 545, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_56 :
    m9aba_06bba_evBoxOk 6 ⟨545, 547, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_57 :
    m9aba_06bba_evBoxOk 6 ⟨547, 549, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_58 :
    m9aba_06bba_evBoxOk 6 ⟨549, 551, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_59 :
    m9aba_06bba_evBoxOk 6 ⟨551, 553, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_60 :
    m9aba_06bba_evBoxOk 6 ⟨553, 555, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_61 :
    m9aba_06bba_evBoxOk 6 ⟨555, 557, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_62 :
    m9aba_06bba_evBoxOk 6 ⟨557, 559, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_63 :
    m9aba_06bba_evBoxOk 6 ⟨559, 561, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_64 :
    m9aba_06bba_evBoxOk 6 ⟨561, 563, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_65 :
    m9aba_06bba_evBoxOk 6 ⟨563, 565, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_66 :
    m9aba_06bba_evBoxOk 6 ⟨565, 567, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_67 :
    m9aba_06bba_evBoxOk 6 ⟨567, 569, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_68 :
    m9aba_06bba_evBoxOk 6 ⟨569, 571, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_69 :
    m9aba_06bba_evBoxOk 6 ⟨571, 573, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_70 :
    m9aba_06bba_evBoxOk 6 ⟨573, 575, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_71 :
    m9aba_06bba_evBoxOk 6 ⟨575, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_72 :
    m9aba_06bba_evBoxOk 6 ⟨577, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_73 :
    m9aba_06bba_evBoxOk 6 ⟨579, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_74 :
    m9aba_06bba_evBoxOk 6 ⟨581, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_75 :
    m9aba_06bba_evBoxOk 6 ⟨583, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_76 :
    m9aba_06bba_evBoxOk 6 ⟨585, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_77 :
    m9aba_06bba_evBoxOk 6 ⟨587, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_78 :
    m9aba_06bba_evBoxOk 6 ⟨589, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_79 :
    m9aba_06bba_evBoxOk 6 ⟨591, 593, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_80 :
    m9aba_06bba_evBoxOk 6 ⟨593, 595, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_81 :
    m9aba_06bba_evBoxOk 6 ⟨595, 597, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_82 :
    m9aba_06bba_evBoxOk 6 ⟨597, 599, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_83 :
    m9aba_06bba_evBoxOk 6 ⟨599, 601, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_84 :
    m9aba_06bba_evBoxOk 6 ⟨601, 602, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_85 :
    m9aba_06bba_evBoxOk 6 ⟨602, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_86 :
    m9aba_06bba_evBoxOk 6 ⟨603, 604, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_87 :
    m9aba_06bba_evBoxOk 6 ⟨604, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_88 :
    m9aba_06bba_evBoxOk 6 ⟨605, 606, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_89 :
    m9aba_06bba_evBoxOk 6 ⟨606, 607, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_90 :
    m9aba_06bba_evBoxOk 6 ⟨607, 608, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_91 :
    m9aba_06bba_evBoxOk 6 ⟨608, 609, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_92 :
    m9aba_06bba_evBoxOk 6 ⟨609, 610, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_93 :
    m9aba_06bba_evBoxOk 6 ⟨610, 611, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_94 :
    m9aba_06bba_evBoxOk 6 ⟨611, 612, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_95 :
    m9aba_06bba_evBoxOk 6 ⟨612, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_96 :
    m9aba_06bba_evBoxOk 6 ⟨613, 614, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_97 :
    m9aba_06bba_evBoxOk 6 ⟨614, 615, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_98 :
    m9aba_06bba_evBoxOk 6 ⟨615, 616, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_99 :
    m9aba_06bba_evBoxOk 6 ⟨616, 617, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_100 :
    m9aba_06bba_evBoxOk 6 ⟨617, 618, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_101 :
    m9aba_06bba_evBoxOk 6 ⟨618, 619, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_102 :
    m9aba_06bba_evBoxOk 6 ⟨619, 620, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_103 :
    m9aba_06bba_evBoxOk 6 ⟨620, 621, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_104 :
    m9aba_06bba_evBoxOk 6 ⟨621, 622, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_105 :
    m9aba_06bba_evBoxOk 6 ⟨622, 623, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_106 :
    m9aba_06bba_evBoxOk 6 ⟨623, 624, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_107 :
    m9aba_06bba_evBoxOk 6 ⟨624, 625, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_108 :
    m9aba_06bba_evBoxOk 6 ⟨1250, 1251, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_109 :
    m9aba_06bba_evBoxOk 6 ⟨1251, 1252, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_110 :
    m9aba_06bba_evBoxOk 6 ⟨1252, 1253, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_111 :
    m9aba_06bba_evBoxOk 6 ⟨1253, 1254, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_112 :
    m9aba_06bba_evBoxOk 6 ⟨1254, 1255, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_113 :
    m9aba_06bba_evBoxOk 6 ⟨1255, 1256, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_114 :
    m9aba_06bba_evBoxOk 6 ⟨1256, 1257, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_115 :
    m9aba_06bba_evBoxOk 6 ⟨1257, 1258, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_116 :
    m9aba_06bba_evBoxOk 6 ⟨1258, 1259, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_117 :
    m9aba_06bba_evBoxOk 6 ⟨1259, 1260, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_118 :
    m9aba_06bba_evBoxOk 6 ⟨1260, 1261, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_119 :
    m9aba_06bba_evBoxOk 6 ⟨1261, 1262, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_120 :
    m9aba_06bba_evBoxOk 6 ⟨1262, 1263, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_121 :
    m9aba_06bba_evBoxOk 6 ⟨1263, 1264, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_122 :
    m9aba_06bba_evBoxOk 6 ⟨1264, 1265, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_123 :
    m9aba_06bba_evBoxOk 6 ⟨1265, 1266, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_124 :
    m9aba_06bba_evBoxOk 6 ⟨1266, 1267, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_125 :
    m9aba_06bba_evBoxOk 6 ⟨1267, 1268, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_126 :
    m9aba_06bba_evBoxOk 6 ⟨1268, 1269, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_127 :
    m9aba_06bba_evBoxOk 6 ⟨1269, 1270, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_128 :
    m9aba_06bba_evBoxOk 6 ⟨1270, 1271, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_129 :
    m9aba_06bba_evBoxOk 6 ⟨1271, 1272, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_130 :
    m9aba_06bba_evBoxOk 6 ⟨1272, 1273, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_131 :
    m9aba_06bba_evBoxOk 6 ⟨1273, 1274, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_132 :
    m9aba_06bba_evBoxOk 6 ⟨1274, 1275, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_133 :
    m9aba_06bba_evBoxOk 6 ⟨1275, 1276, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_134 :
    m9aba_06bba_evBoxOk 6 ⟨638, 639, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_135 :
    m9aba_06bba_evBoxOk 6 ⟨639, 640, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_136 :
    m9aba_06bba_evBoxOk 6 ⟨640, 641, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_137 :
    m9aba_06bba_evBoxOk 6 ⟨641, 642, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_138 :
    m9aba_06bba_evBoxOk 6 ⟨642, 643, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_139 :
    m9aba_06bba_evBoxOk 6 ⟨643, 644, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_140 :
    m9aba_06bba_evBoxOk 6 ⟨644, 645, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_141 :
    m9aba_06bba_evBoxOk 6 ⟨645, 646, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_142 :
    m9aba_06bba_evBoxOk 6 ⟨646, 647, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_143 :
    m9aba_06bba_evBoxOk 6 ⟨647, 648, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_144 :
    m9aba_06bba_evBoxOk 6 ⟨648, 649, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_145 :
    m9aba_06bba_evBoxOk 6 ⟨649, 650, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_146 :
    m9aba_06bba_evBoxOk 6 ⟨650, 651, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_147 :
    m9aba_06bba_evBoxOk 6 ⟨651, 652, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_148 :
    m9aba_06bba_evBoxOk 6 ⟨652, 653, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_149 :
    m9aba_06bba_evBoxOk 6 ⟨653, 654, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_150 :
    m9aba_06bba_evBoxOk 6 ⟨654, 655, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_151 :
    m9aba_06bba_evBoxOk 6 ⟨655, 656, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_152 :
    m9aba_06bba_evBoxOk 6 ⟨656, 657, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_153 :
    m9aba_06bba_evBoxOk 6 ⟨657, 658, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_154 :
    m9aba_06bba_evBoxOk 6 ⟨658, 659, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_155 :
    m9aba_06bba_evBoxOk 6 ⟨659, 660, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_156 :
    m9aba_06bba_evBoxOk 6 ⟨660, 661, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_157 :
    m9aba_06bba_evBoxOk 6 ⟨661, 662, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_158 :
    m9aba_06bba_evBoxOk 6 ⟨331, 332, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_159 :
    m9aba_06bba_evBoxOk 6 ⟨332, 333, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_160 :
    m9aba_06bba_evBoxOk 6 ⟨333, 334, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_161 :
    m9aba_06bba_evBoxOk 6 ⟨334, 335, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_162 :
    m9aba_06bba_evBoxOk 6 ⟨335, 336, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_163 :
    m9aba_06bba_evBoxOk 6 ⟨336, 337, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_164 :
    m9aba_06bba_evBoxOk 6 ⟨337, 338, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_165 :
    m9aba_06bba_evBoxOk 6 ⟨338, 339, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_166 :
    m9aba_06bba_evBoxOk 6 ⟨339, 340, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_167 :
    m9aba_06bba_evBoxOk 6 ⟨340, 341, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_168 :
    m9aba_06bba_evBoxOk 6 ⟨341, 342, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_169 :
    m9aba_06bba_evBoxOk 6 ⟨342, 343, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_170 :
    m9aba_06bba_evBoxOk 6 ⟨343, 344, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_171 :
    m9aba_06bba_evBoxOk 6 ⟨344, 345, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_172 :
    m9aba_06bba_evBoxOk 6 ⟨345, 346, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_173 :
    m9aba_06bba_evBoxOk 6 ⟨346, 347, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_174 :
    m9aba_06bba_evBoxOk 6 ⟨347, 348, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_175 :
    m9aba_06bba_evBoxOk 6 ⟨348, 349, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_176 :
    m9aba_06bba_evBoxOk 6 ⟨349, 350, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_177 :
    m9aba_06bba_evBoxOk 6 ⟨350, 351, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_178 :
    m9aba_06bba_evBoxOk 6 ⟨351, 352, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_179 :
    m9aba_06bba_evBoxOk 6 ⟨352, 353, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_180 :
    m9aba_06bba_evBoxOk 6 ⟨353, 354, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_181 :
    m9aba_06bba_evBoxOk 6 ⟨354, 355, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_182 :
    m9aba_06bba_evBoxOk 6 ⟨355, 356, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_183 :
    m9aba_06bba_evBoxOk 6 ⟨356, 357, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_184 :
    m9aba_06bba_evBoxOk 6 ⟨357, 358, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_185 :
    m9aba_06bba_evBoxOk 6 ⟨358, 359, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_186 :
    m9aba_06bba_evBoxOk 6 ⟨359, 360, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_187 :
    m9aba_06bba_evBoxOk 6 ⟨180, 181, 16, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_188 :
    m9aba_06bba_evBoxOk 6 ⟨181, 182, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_189 :
    m9aba_06bba_evBoxOk 6 ⟨182, 183, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_190 :
    m9aba_06bba_evBoxOk 6 ⟨183, 184, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_191 :
    m9aba_06bba_evBoxOk 6 ⟨184, 185, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_192 :
    m9aba_06bba_evBoxOk 6 ⟨185, 186, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_193 :
    m9aba_06bba_evBoxOk 6 ⟨186, 187, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_194 :
    m9aba_06bba_evBoxOk 6 ⟨187, 188, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_195 :
    m9aba_06bba_evBoxOk 6 ⟨188, 189, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_196 :
    m9aba_06bba_evBoxOk 6 ⟨189, 190, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_197 :
    m9aba_06bba_evBoxOk 6 ⟨190, 191, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_198 :
    m9aba_06bba_evBoxOk 6 ⟨191, 192, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_199 :
    m9aba_06bba_evBoxOk 6 ⟨192, 193, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_200 :
    m9aba_06bba_evBoxOk 6 ⟨193, 194, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_201 :
    m9aba_06bba_evBoxOk 6 ⟨194, 195, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_202 :
    m9aba_06bba_evBoxOk 6 ⟨195, 196, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_203 :
    m9aba_06bba_evBoxOk 6 ⟨196, 197, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_204 :
    m9aba_06bba_evBoxOk 6 ⟨197, 198, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_205 :
    m9aba_06bba_evBoxOk 6 ⟨198, 199, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_206 :
    m9aba_06bba_evBoxOk 6 ⟨199, 200, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_207 :
    m9aba_06bba_evBoxOk 6 ⟨200, 201, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_208 :
    m9aba_06bba_evBoxOk 6 ⟨201, 202, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_209 :
    m9aba_06bba_evBoxOk 6 ⟨202, 203, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_210 :
    m9aba_06bba_evBoxOk 6 ⟨203, 204, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_211 :
    m9aba_06bba_evBoxOk 6 ⟨204, 205, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_212 :
    m9aba_06bba_evBoxOk 6 ⟨205, 206, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_213 :
    m9aba_06bba_evBoxOk 6 ⟨206, 207, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_214 :
    m9aba_06bba_evBoxOk 6 ⟨207, 208, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_215 :
    m9aba_06bba_evBoxOk 6 ⟨208, 209, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_216 :
    m9aba_06bba_evBoxOk 6 ⟨209, 210, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_217 :
    m9aba_06bba_evBoxOk 6 ⟨210, 211, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_218 :
    m9aba_06bba_evBoxOk 6 ⟨211, 213, 16, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_219 :
    m9aba_06bba_evBoxOk 6 ⟨213, 215, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_220 :
    m9aba_06bba_evBoxOk 6 ⟨215, 217, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_221 :
    m9aba_06bba_evBoxOk 6 ⟨217, 219, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_222 :
    m9aba_06bba_evBoxOk 6 ⟨219, 221, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_223 :
    m9aba_06bba_evBoxOk 6 ⟨221, 223, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_224 :
    m9aba_06bba_evBoxOk 6 ⟨223, 225, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_225 :
    m9aba_06bba_evBoxOk 6 ⟨225, 227, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_226 :
    m9aba_06bba_evBoxOk 6 ⟨227, 229, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_227 :
    m9aba_06bba_evBoxOk 6 ⟨229, 231, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_228 :
    m9aba_06bba_evBoxOk 6 ⟨231, 233, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_229 :
    m9aba_06bba_evBoxOk 6 ⟨233, 235, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_230 :
    m9aba_06bba_evBoxOk 6 ⟨235, 237, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_231 :
    m9aba_06bba_evBoxOk 6 ⟨237, 239, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_232 :
    m9aba_06bba_evBoxOk 6 ⟨239, 241, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_233 :
    m9aba_06bba_evBoxOk 6 ⟨241, 243, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_234 :
    m9aba_06bba_evBoxOk 6 ⟨243, 245, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_235 :
    m9aba_06bba_evBoxOk 6 ⟨245, 247, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_236 :
    m9aba_06bba_evBoxOk 6 ⟨247, 249, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_237 :
    m9aba_06bba_evBoxOk 6 ⟨249, 251, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_238 :
    m9aba_06bba_evBoxOk 6 ⟨251, 253, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_239 :
    m9aba_06bba_evBoxOk 6 ⟨253, 255, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_240 :
    m9aba_06bba_evBoxOk 6 ⟨255, 257, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_241 :
    m9aba_06bba_evBoxOk 6 ⟨257, 259, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_242 :
    m9aba_06bba_evBoxOk 6 ⟨259, 261, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_243 :
    m9aba_06bba_evBoxOk 6 ⟨261, 265, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_244 :
    m9aba_06bba_evBoxOk 6 ⟨265, 269, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_245 :
    m9aba_06bba_evBoxOk 6 ⟨269, 273, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_246 :
    m9aba_06bba_evBoxOk 6 ⟨273, 277, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_247 :
    m9aba_06bba_evBoxOk 6 ⟨277, 281, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_248 :
    m9aba_06bba_evBoxOk 6 ⟨281, 285, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_249 :
    m9aba_06bba_evBoxOk 6 ⟨285, 289, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_250 :
    m9aba_06bba_evBoxOk 6 ⟨289, 293, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_251 :
    m9aba_06bba_evBoxOk 6 ⟨293, 297, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_252 :
    m9aba_06bba_evBoxOk 6 ⟨297, 301, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_253 :
    m9aba_06bba_evBoxOk 6 ⟨301, 305, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_254 :
    m9aba_06bba_evBoxOk 6 ⟨305, 309, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_255 :
    m9aba_06bba_evBoxOk 6 ⟨309, 313, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_256 :
    m9aba_06bba_evBoxOk 6 ⟨313, 317, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_257 :
    m9aba_06bba_evBoxOk 6 ⟨317, 321, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_258 :
    m9aba_06bba_evBoxOk 6 ⟨321, 325, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_259 :
    m9aba_06bba_evBoxOk 6 ⟨325, 329, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_260 :
    m9aba_06bba_evBoxOk 6 ⟨329, 333, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_261 :
    m9aba_06bba_evBoxOk 6 ⟨333, 337, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_262 :
    m9aba_06bba_evBoxOk 6 ⟨337, 341, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_263 :
    m9aba_06bba_evBoxOk 6 ⟨341, 345, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_264 :
    m9aba_06bba_evBoxOk 6 ⟨345, 349, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_265 :
    m9aba_06bba_evBoxOk 6 ⟨349, 353, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_266 :
    m9aba_06bba_evBoxOk 6 ⟨353, 361, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_267 :
    m9aba_06bba_evBoxOk 6 ⟨361, 369, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_268 :
    m9aba_06bba_evBoxOk 6 ⟨369, 377, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_269 :
    m9aba_06bba_evBoxOk 6 ⟨377, 385, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_270 :
    m9aba_06bba_evBoxOk 6 ⟨385, 393, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_271 :
    m9aba_06bba_evBoxOk 6 ⟨393, 401, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_272 :
    m9aba_06bba_evBoxOk 6 ⟨401, 409, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_273 :
    m9aba_06bba_evBoxOk 6 ⟨409, 417, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_274 :
    m9aba_06bba_evBoxOk 6 ⟨417, 425, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_275 :
    m9aba_06bba_evBoxOk 6 ⟨425, 433, 16, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_276 :
    m9aba_06bba_evBoxOk 6 ⟨433, 441, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_277 :
    m9aba_06bba_evBoxOk 6 ⟨441, 449, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_278 :
    m9aba_06bba_evBoxOk 6 ⟨449, 457, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_279 :
    m9aba_06bba_evBoxOk 6 ⟨457, 465, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_280 :
    m9aba_06bba_evBoxOk 6 ⟨465, 473, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_281 :
    m9aba_06bba_evBoxOk 6 ⟨473, 481, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_282 :
    m9aba_06bba_evBoxOk 6 ⟨481, 489, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_283 :
    m9aba_06bba_evBoxOk 6 ⟨489, 497, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_284 :
    m9aba_06bba_evBoxOk 6 ⟨497, 505, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_285 :
    m9aba_06bba_evBoxOk 6 ⟨505, 513, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_286 :
    m9aba_06bba_evBoxOk 6 ⟨513, 521, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_287 :
    m9aba_06bba_evBoxOk 6 ⟨521, 529, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_288 :
    m9aba_06bba_evBoxOk 6 ⟨529, 537, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_289 :
    m9aba_06bba_evBoxOk 6 ⟨537, 553, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_290 :
    m9aba_06bba_evBoxOk 6 ⟨553, 569, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_291 :
    m9aba_06bba_evBoxOk 6 ⟨569, 585, 16, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_292 :
    m9aba_06bba_evBoxOk 6 ⟨585, 601, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_293 :
    m9aba_06bba_evBoxOk 6 ⟨601, 617, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_294 :
    m9aba_06bba_evBoxOk 6 ⟨617, 633, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_295 :
    m9aba_06bba_evBoxOk 6 ⟨633, 649, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_296 :
    m9aba_06bba_evBoxOk 6 ⟨649, 665, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_297 :
    m9aba_06bba_evBoxOk 6 ⟨665, 681, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_298 :
    m9aba_06bba_evBoxOk 6 ⟨681, 697, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_299 :
    m9aba_06bba_evBoxOk 6 ⟨697, 713, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_300 :
    m9aba_06bba_evBoxOk 6 ⟨713, 729, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_301 :
    m9aba_06bba_evBoxOk 6 ⟨729, 745, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_302 :
    m9aba_06bba_evBoxOk 6 ⟨745, 768, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_m11 m9aba_06bba_m12 m9aba_06bba_m22
      m9aba_06bba_m11Col m9aba_06bba_m12Col m9aba_06bba_m22Col
      m9aba_06bba_hsI m9aba_06bba_hσI m9aba_06bba_heI
      6 48 1
      553 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_m11 m9aba_06bba_m12 m9aba_06bba_m22
      m9aba_06bba_m11Col m9aba_06bba_m12Col m9aba_06bba_m22Col
      m9aba_06bba_hsI m9aba_06bba_hσI m9aba_06bba_heI
      6 48 1
      7 1 (m9aba_06bba_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_59 <|
  hr
private theorem m9aba_06bba_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_m11 m9aba_06bba_m12 m9aba_06bba_m22
      m9aba_06bba_m11Col m9aba_06bba_m12Col m9aba_06bba_m22Col
      m9aba_06bba_hsI m9aba_06bba_hσI m9aba_06bba_heI
      6 48 1
      1262 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_m11 m9aba_06bba_m12 m9aba_06bba_m22
      m9aba_06bba_m11Col m9aba_06bba_m12Col m9aba_06bba_m22Col
      m9aba_06bba_hsI m9aba_06bba_hσI m9aba_06bba_heI
      6 48 1
      553 64 (m9aba_06bba_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_119 <|
  hr
private theorem m9aba_06bba_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_m11 m9aba_06bba_m12 m9aba_06bba_m22
      m9aba_06bba_m11Col m9aba_06bba_m12Col m9aba_06bba_m22Col
      m9aba_06bba_hsI m9aba_06bba_hσI m9aba_06bba_heI
      6 48 1
      353 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_m11 m9aba_06bba_m12 m9aba_06bba_m22
      m9aba_06bba_m11Col m9aba_06bba_m12Col m9aba_06bba_m22Col
      m9aba_06bba_hsI m9aba_06bba_hσI m9aba_06bba_heI
      6 48 1
      1262 128 (m9aba_06bba_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_179 <|
  hr
private theorem m9aba_06bba_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_m11 m9aba_06bba_m12 m9aba_06bba_m22
      m9aba_06bba_m11Col m9aba_06bba_m12Col m9aba_06bba_m22Col
      m9aba_06bba_hsI m9aba_06bba_hσI m9aba_06bba_heI
      6 48 1
      255 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_m11 m9aba_06bba_m12 m9aba_06bba_m22
      m9aba_06bba_m11Col m9aba_06bba_m12Col m9aba_06bba_m22Col
      m9aba_06bba_hsI m9aba_06bba_hσI m9aba_06bba_heI
      6 48 1
      353 32 (m9aba_06bba_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_239 <|
  hr
private theorem m9aba_06bba_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_m11 m9aba_06bba_m12 m9aba_06bba_m22
      m9aba_06bba_m11Col m9aba_06bba_m12Col m9aba_06bba_m22Col
      m9aba_06bba_hsI m9aba_06bba_hσI m9aba_06bba_heI
      6 48 1
      713 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_m11 m9aba_06bba_m12 m9aba_06bba_m22
      m9aba_06bba_m11Col m9aba_06bba_m12Col m9aba_06bba_m22Col
      m9aba_06bba_hsI m9aba_06bba_hσI m9aba_06bba_heI
      6 48 1
      255 16 (m9aba_06bba_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_299 <|
  hr
private theorem m9aba_06bba_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_m11 m9aba_06bba_m12 m9aba_06bba_m22
      m9aba_06bba_m11Col m9aba_06bba_m12Col m9aba_06bba_m22Col
      m9aba_06bba_hsI m9aba_06bba_hσI m9aba_06bba_heI
      6 48 1
      713 16 m9aba_06bba_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_ev6_302 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9aba_06bba_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_m11 m9aba_06bba_m12 m9aba_06bba_m22
      m9aba_06bba_m11Col m9aba_06bba_m12Col m9aba_06bba_m22Col
      m9aba_06bba_hsI m9aba_06bba_hσI m9aba_06bba_heI
      6 48 1
      7 1 m9aba_06bba_ev6_boxes = true :=
  m9aba_06bba_ev6_ok_s0 <|
  m9aba_06bba_ev6_ok_s1 <|
  m9aba_06bba_ev6_ok_s2 <|
  m9aba_06bba_ev6_ok_s3 <|
  m9aba_06bba_ev6_ok_s4 <|
  m9aba_06bba_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
