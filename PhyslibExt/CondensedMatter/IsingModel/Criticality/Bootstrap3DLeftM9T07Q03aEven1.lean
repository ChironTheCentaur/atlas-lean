/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07Q03aCore

/-!
# Mixed Even Chunk 1 for `[0.516,0.5165]x[1.398,1.3985]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `m9t07q_03a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07q_03a_ev2_0 :
    m9t07q_03a_evBoxOk 2 ⟨384, 385, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_1 :
    m9t07q_03a_evBoxOk 2 ⟨385, 387, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_2 :
    m9t07q_03a_evBoxOk 2 ⟨387, 389, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_3 :
    m9t07q_03a_evBoxOk 2 ⟨389, 390, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_4 :
    m9t07q_03a_evBoxOk 2 ⟨390, 391, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_5 :
    m9t07q_03a_evBoxOk 2 ⟨391, 392, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_6 :
    m9t07q_03a_evBoxOk 2 ⟨392, 393, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_7 :
    m9t07q_03a_evBoxOk 2 ⟨393, 394, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_8 :
    m9t07q_03a_evBoxOk 2 ⟨394, 395, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_9 :
    m9t07q_03a_evBoxOk 2 ⟨395, 397, 128, 23, 9, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_10 :
    m9t07q_03a_evBoxOk 2 ⟨397, 399, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_11 :
    m9t07q_03a_evBoxOk 2 ⟨399, 401, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_12 :
    m9t07q_03a_evBoxOk 2 ⟨401, 403, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_13 :
    m9t07q_03a_evBoxOk 2 ⟨403, 405, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_14 :
    m9t07q_03a_evBoxOk 2 ⟨405, 407, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_15 :
    m9t07q_03a_evBoxOk 2 ⟨407, 411, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_16 :
    m9t07q_03a_evBoxOk 2 ⟨411, 415, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_17 :
    m9t07q_03a_evBoxOk 2 ⟨415, 419, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_18 :
    m9t07q_03a_evBoxOk 2 ⟨419, 423, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_19 :
    m9t07q_03a_evBoxOk 2 ⟨423, 427, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_20 :
    m9t07q_03a_evBoxOk 2 ⟨427, 431, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_21 :
    m9t07q_03a_evBoxOk 2 ⟨431, 435, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_22 :
    m9t07q_03a_evBoxOk 2 ⟨435, 439, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_23 :
    m9t07q_03a_evBoxOk 2 ⟨439, 443, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_24 :
    m9t07q_03a_evBoxOk 2 ⟨443, 447, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_25 :
    m9t07q_03a_evBoxOk 2 ⟨447, 451, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_26 :
    m9t07q_03a_evBoxOk 2 ⟨451, 455, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_27 :
    m9t07q_03a_evBoxOk 2 ⟨455, 459, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_28 :
    m9t07q_03a_evBoxOk 2 ⟨459, 463, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_29 :
    m9t07q_03a_evBoxOk 2 ⟨463, 467, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_30 :
    m9t07q_03a_evBoxOk 2 ⟨467, 471, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_31 :
    m9t07q_03a_evBoxOk 2 ⟨471, 475, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_32 :
    m9t07q_03a_evBoxOk 2 ⟨475, 479, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_33 :
    m9t07q_03a_evBoxOk 2 ⟨479, 483, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_34 :
    m9t07q_03a_evBoxOk 2 ⟨483, 487, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_35 :
    m9t07q_03a_evBoxOk 2 ⟨487, 491, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_36 :
    m9t07q_03a_evBoxOk 2 ⟨491, 495, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_37 :
    m9t07q_03a_evBoxOk 2 ⟨495, 499, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_38 :
    m9t07q_03a_evBoxOk 2 ⟨499, 503, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_39 :
    m9t07q_03a_evBoxOk 2 ⟨503, 507, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_40 :
    m9t07q_03a_evBoxOk 2 ⟨507, 511, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_41 :
    m9t07q_03a_evBoxOk 2 ⟨511, 515, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_42 :
    m9t07q_03a_evBoxOk 2 ⟨515, 519, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_43 :
    m9t07q_03a_evBoxOk 2 ⟨519, 521, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_44 :
    m9t07q_03a_evBoxOk 2 ⟨521, 523, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_45 :
    m9t07q_03a_evBoxOk 2 ⟨523, 525, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_46 :
    m9t07q_03a_evBoxOk 2 ⟨525, 527, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_47 :
    m9t07q_03a_evBoxOk 2 ⟨527, 529, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_48 :
    m9t07q_03a_evBoxOk 2 ⟨529, 531, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_49 :
    m9t07q_03a_evBoxOk 2 ⟨531, 533, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_50 :
    m9t07q_03a_evBoxOk 2 ⟨533, 535, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_51 :
    m9t07q_03a_evBoxOk 2 ⟨535, 537, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_52 :
    m9t07q_03a_evBoxOk 2 ⟨537, 539, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_53 :
    m9t07q_03a_evBoxOk 2 ⟨539, 541, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_54 :
    m9t07q_03a_evBoxOk 2 ⟨541, 543, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_55 :
    m9t07q_03a_evBoxOk 2 ⟨543, 545, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_56 :
    m9t07q_03a_evBoxOk 2 ⟨545, 547, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_57 :
    m9t07q_03a_evBoxOk 2 ⟨547, 549, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_58 :
    m9t07q_03a_evBoxOk 2 ⟨549, 550, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_59 :
    m9t07q_03a_evBoxOk 2 ⟨550, 551, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_60 :
    m9t07q_03a_evBoxOk 2 ⟨551, 552, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_61 :
    m9t07q_03a_evBoxOk 2 ⟨552, 553, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_62 :
    m9t07q_03a_evBoxOk 2 ⟨553, 554, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_63 :
    m9t07q_03a_evBoxOk 2 ⟨554, 555, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_64 :
    m9t07q_03a_evBoxOk 2 ⟨555, 556, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_65 :
    m9t07q_03a_evBoxOk 2 ⟨556, 557, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_66 :
    m9t07q_03a_evBoxOk 2 ⟨557, 558, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_67 :
    m9t07q_03a_evBoxOk 2 ⟨558, 559, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_68 :
    m9t07q_03a_evBoxOk 2 ⟨559, 560, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_69 :
    m9t07q_03a_evBoxOk 2 ⟨560, 561, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_70 :
    m9t07q_03a_evBoxOk 2 ⟨561, 562, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_71 :
    m9t07q_03a_evBoxOk 2 ⟨562, 563, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_72 :
    m9t07q_03a_evBoxOk 2 ⟨563, 564, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_73 :
    m9t07q_03a_evBoxOk 2 ⟨564, 565, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_74 :
    m9t07q_03a_evBoxOk 2 ⟨565, 566, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_75 :
    m9t07q_03a_evBoxOk 2 ⟨566, 567, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_76 :
    m9t07q_03a_evBoxOk 2 ⟨567, 568, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_77 :
    m9t07q_03a_evBoxOk 2 ⟨568, 569, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_78 :
    m9t07q_03a_evBoxOk 2 ⟨569, 570, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_79 :
    m9t07q_03a_evBoxOk 2 ⟨570, 571, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_80 :
    m9t07q_03a_evBoxOk 2 ⟨571, 572, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_81 :
    m9t07q_03a_evBoxOk 2 ⟨572, 573, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_82 :
    m9t07q_03a_evBoxOk 2 ⟨573, 574, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_83 :
    m9t07q_03a_evBoxOk 2 ⟨574, 575, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_84 :
    m9t07q_03a_evBoxOk 2 ⟨575, 576, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_85 :
    m9t07q_03a_evBoxOk 2 ⟨576, 577, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_86 :
    m9t07q_03a_evBoxOk 2 ⟨577, 578, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_87 :
    m9t07q_03a_evBoxOk 2 ⟨578, 579, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_88 :
    m9t07q_03a_evBoxOk 2 ⟨579, 580, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_89 :
    m9t07q_03a_evBoxOk 2 ⟨580, 581, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_90 :
    m9t07q_03a_evBoxOk 2 ⟨581, 582, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_91 :
    m9t07q_03a_evBoxOk 2 ⟨582, 583, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_92 :
    m9t07q_03a_evBoxOk 2 ⟨583, 584, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_93 :
    m9t07q_03a_evBoxOk 2 ⟨584, 585, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_94 :
    m9t07q_03a_evBoxOk 2 ⟨585, 586, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_95 :
    m9t07q_03a_evBoxOk 2 ⟨586, 587, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_96 :
    m9t07q_03a_evBoxOk 2 ⟨587, 588, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_97 :
    m9t07q_03a_evBoxOk 2 ⟨588, 589, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_98 :
    m9t07q_03a_evBoxOk 2 ⟨589, 590, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_99 :
    m9t07q_03a_evBoxOk 2 ⟨590, 591, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_100 :
    m9t07q_03a_evBoxOk 2 ⟨591, 592, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_101 :
    m9t07q_03a_evBoxOk 2 ⟨592, 593, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_102 :
    m9t07q_03a_evBoxOk 2 ⟨593, 594, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_103 :
    m9t07q_03a_evBoxOk 2 ⟨594, 595, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_104 :
    m9t07q_03a_evBoxOk 2 ⟨595, 596, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_105 :
    m9t07q_03a_evBoxOk 2 ⟨298, 299, 64, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_106 :
    m9t07q_03a_evBoxOk 2 ⟨299, 300, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_107 :
    m9t07q_03a_evBoxOk 2 ⟨300, 301, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_108 :
    m9t07q_03a_evBoxOk 2 ⟨301, 302, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_109 :
    m9t07q_03a_evBoxOk 2 ⟨302, 303, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_110 :
    m9t07q_03a_evBoxOk 2 ⟨303, 304, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_111 :
    m9t07q_03a_evBoxOk 2 ⟨304, 305, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_112 :
    m9t07q_03a_evBoxOk 2 ⟨305, 306, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_113 :
    m9t07q_03a_evBoxOk 2 ⟨306, 307, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_114 :
    m9t07q_03a_evBoxOk 2 ⟨307, 308, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_115 :
    m9t07q_03a_evBoxOk 2 ⟨308, 309, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_116 :
    m9t07q_03a_evBoxOk 2 ⟨309, 310, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_117 :
    m9t07q_03a_evBoxOk 2 ⟨310, 311, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_118 :
    m9t07q_03a_evBoxOk 2 ⟨311, 312, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_119 :
    m9t07q_03a_evBoxOk 2 ⟨312, 313, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_120 :
    m9t07q_03a_evBoxOk 2 ⟨313, 314, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_121 :
    m9t07q_03a_evBoxOk 2 ⟨314, 315, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_122 :
    m9t07q_03a_evBoxOk 2 ⟨315, 316, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_123 :
    m9t07q_03a_evBoxOk 2 ⟨316, 317, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_124 :
    m9t07q_03a_evBoxOk 2 ⟨317, 318, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_125 :
    m9t07q_03a_evBoxOk 2 ⟨318, 319, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_126 :
    m9t07q_03a_evBoxOk 2 ⟨319, 320, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_127 :
    m9t07q_03a_evBoxOk 2 ⟨320, 321, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_128 :
    m9t07q_03a_evBoxOk 2 ⟨321, 322, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_129 :
    m9t07q_03a_evBoxOk 2 ⟨322, 323, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_130 :
    m9t07q_03a_evBoxOk 2 ⟨323, 324, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_131 :
    m9t07q_03a_evBoxOk 2 ⟨324, 325, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_132 :
    m9t07q_03a_evBoxOk 2 ⟨325, 326, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_133 :
    m9t07q_03a_evBoxOk 2 ⟨326, 327, 64, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_134 :
    m9t07q_03a_evBoxOk 2 ⟨327, 328, 64, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_135 :
    m9t07q_03a_evBoxOk 2 ⟨328, 329, 64, 22, 9, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_136 :
    m9t07q_03a_evBoxOk 2 ⟨658, 659, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_137 :
    m9t07q_03a_evBoxOk 2 ⟨659, 660, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_138 :
    m9t07q_03a_evBoxOk 2 ⟨660, 661, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_139 :
    m9t07q_03a_evBoxOk 2 ⟨661, 662, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_140 :
    m9t07q_03a_evBoxOk 2 ⟨662, 663, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_141 :
    m9t07q_03a_evBoxOk 2 ⟨663, 664, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_142 :
    m9t07q_03a_evBoxOk 2 ⟨664, 665, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_143 :
    m9t07q_03a_evBoxOk 2 ⟨665, 666, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_144 :
    m9t07q_03a_evBoxOk 2 ⟨666, 667, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_145 :
    m9t07q_03a_evBoxOk 2 ⟨667, 668, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_146 :
    m9t07q_03a_evBoxOk 2 ⟨668, 669, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_147 :
    m9t07q_03a_evBoxOk 2 ⟨669, 670, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_148 :
    m9t07q_03a_evBoxOk 2 ⟨670, 671, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_149 :
    m9t07q_03a_evBoxOk 2 ⟨671, 672, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_150 :
    m9t07q_03a_evBoxOk 2 ⟨672, 673, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_151 :
    m9t07q_03a_evBoxOk 2 ⟨673, 674, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_152 :
    m9t07q_03a_evBoxOk 2 ⟨674, 675, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_153 :
    m9t07q_03a_evBoxOk 2 ⟨675, 676, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_154 :
    m9t07q_03a_evBoxOk 2 ⟨676, 677, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_155 :
    m9t07q_03a_evBoxOk 2 ⟨677, 678, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_156 :
    m9t07q_03a_evBoxOk 2 ⟨678, 679, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_157 :
    m9t07q_03a_evBoxOk 2 ⟨679, 680, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_158 :
    m9t07q_03a_evBoxOk 2 ⟨340, 341, 64, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_159 :
    m9t07q_03a_evBoxOk 2 ⟨341, 342, 64, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_160 :
    m9t07q_03a_evBoxOk 2 ⟨342, 343, 64, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_161 :
    m9t07q_03a_evBoxOk 2 ⟨343, 344, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_162 :
    m9t07q_03a_evBoxOk 2 ⟨344, 345, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_163 :
    m9t07q_03a_evBoxOk 2 ⟨345, 346, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_164 :
    m9t07q_03a_evBoxOk 2 ⟨346, 347, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_165 :
    m9t07q_03a_evBoxOk 2 ⟨347, 348, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_166 :
    m9t07q_03a_evBoxOk 2 ⟨348, 349, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_167 :
    m9t07q_03a_evBoxOk 2 ⟨349, 350, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_168 :
    m9t07q_03a_evBoxOk 2 ⟨350, 351, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_169 :
    m9t07q_03a_evBoxOk 2 ⟨351, 352, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_170 :
    m9t07q_03a_evBoxOk 2 ⟨352, 353, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_171 :
    m9t07q_03a_evBoxOk 2 ⟨353, 354, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_172 :
    m9t07q_03a_evBoxOk 2 ⟨708, 709, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_173 :
    m9t07q_03a_evBoxOk 2 ⟨709, 710, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_174 :
    m9t07q_03a_evBoxOk 2 ⟨710, 711, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_175 :
    m9t07q_03a_evBoxOk 2 ⟨711, 712, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_176 :
    m9t07q_03a_evBoxOk 2 ⟨712, 713, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_177 :
    m9t07q_03a_evBoxOk 2 ⟨713, 714, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_178 :
    m9t07q_03a_evBoxOk 2 ⟨714, 715, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_179 :
    m9t07q_03a_evBoxOk 2 ⟨715, 716, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_180 :
    m9t07q_03a_evBoxOk 2 ⟨716, 717, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_181 :
    m9t07q_03a_evBoxOk 2 ⟨717, 718, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_182 :
    m9t07q_03a_evBoxOk 2 ⟨718, 719, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_183 :
    m9t07q_03a_evBoxOk 2 ⟨719, 720, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_184 :
    m9t07q_03a_evBoxOk 2 ⟨720, 721, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_185 :
    m9t07q_03a_evBoxOk 2 ⟨721, 722, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_186 :
    m9t07q_03a_evBoxOk 2 ⟨722, 723, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_187 :
    m9t07q_03a_evBoxOk 2 ⟨723, 724, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_188 :
    m9t07q_03a_evBoxOk 2 ⟨724, 725, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_189 :
    m9t07q_03a_evBoxOk 2 ⟨725, 726, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_190 :
    m9t07q_03a_evBoxOk 2 ⟨726, 727, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_191 :
    m9t07q_03a_evBoxOk 2 ⟨727, 728, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_192 :
    m9t07q_03a_evBoxOk 2 ⟨728, 729, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_193 :
    m9t07q_03a_evBoxOk 2 ⟨729, 730, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_194 :
    m9t07q_03a_evBoxOk 2 ⟨730, 731, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_195 :
    m9t07q_03a_evBoxOk 2 ⟨731, 732, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_196 :
    m9t07q_03a_evBoxOk 2 ⟨732, 733, 128, 22, 10, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_197 :
    m9t07q_03a_evBoxOk 2 ⟨1466, 1467, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_198 :
    m9t07q_03a_evBoxOk 2 ⟨1467, 1468, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_199 :
    m9t07q_03a_evBoxOk 2 ⟨1468, 1469, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_200 :
    m9t07q_03a_evBoxOk 2 ⟨1469, 1470, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_201 :
    m9t07q_03a_evBoxOk 2 ⟨1470, 1471, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_202 :
    m9t07q_03a_evBoxOk 2 ⟨1471, 1472, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_203 :
    m9t07q_03a_evBoxOk 2 ⟨1472, 1473, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_204 :
    m9t07q_03a_evBoxOk 2 ⟨1473, 1475, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_205 :
    m9t07q_03a_evBoxOk 2 ⟨1475, 1477, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_206 :
    m9t07q_03a_evBoxOk 2 ⟨1477, 1479, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_207 :
    m9t07q_03a_evBoxOk 2 ⟨1479, 1481, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_208 :
    m9t07q_03a_evBoxOk 2 ⟨1481, 1483, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_209 :
    m9t07q_03a_evBoxOk 2 ⟨1483, 1485, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_210 :
    m9t07q_03a_evBoxOk 2 ⟨1485, 1487, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_211 :
    m9t07q_03a_evBoxOk 2 ⟨1487, 1489, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_212 :
    m9t07q_03a_evBoxOk 2 ⟨1489, 1491, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_213 :
    m9t07q_03a_evBoxOk 2 ⟨1491, 1493, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_214 :
    m9t07q_03a_evBoxOk 2 ⟨1493, 1495, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_215 :
    m9t07q_03a_evBoxOk 2 ⟨1495, 1497, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_216 :
    m9t07q_03a_evBoxOk 2 ⟨1497, 1499, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_217 :
    m9t07q_03a_evBoxOk 2 ⟨1499, 1501, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_218 :
    m9t07q_03a_evBoxOk 2 ⟨1501, 1503, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_219 :
    m9t07q_03a_evBoxOk 2 ⟨1503, 1505, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_220 :
    m9t07q_03a_evBoxOk 2 ⟨1505, 1507, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_221 :
    m9t07q_03a_evBoxOk 2 ⟨1507, 1509, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_222 :
    m9t07q_03a_evBoxOk 2 ⟨1509, 1511, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_223 :
    m9t07q_03a_evBoxOk 2 ⟨1511, 1513, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_224 :
    m9t07q_03a_evBoxOk 2 ⟨1513, 1515, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_225 :
    m9t07q_03a_evBoxOk 2 ⟨1515, 1519, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_226 :
    m9t07q_03a_evBoxOk 2 ⟨1519, 1523, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_227 :
    m9t07q_03a_evBoxOk 2 ⟨1523, 1527, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_228 :
    m9t07q_03a_evBoxOk 2 ⟨1527, 1531, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_229 :
    m9t07q_03a_evBoxOk 2 ⟨1531, 1535, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_230 :
    m9t07q_03a_evBoxOk 2 ⟨1535, 1539, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_231 :
    m9t07q_03a_evBoxOk 2 ⟨1539, 1543, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_232 :
    m9t07q_03a_evBoxOk 2 ⟨1543, 1547, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_233 :
    m9t07q_03a_evBoxOk 2 ⟨1547, 1551, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_234 :
    m9t07q_03a_evBoxOk 2 ⟨1551, 1555, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_235 :
    m9t07q_03a_evBoxOk 2 ⟨1555, 1559, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_236 :
    m9t07q_03a_evBoxOk 2 ⟨1559, 1563, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_237 :
    m9t07q_03a_evBoxOk 2 ⟨1563, 1567, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_238 :
    m9t07q_03a_evBoxOk 2 ⟨1567, 1571, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_239 :
    m9t07q_03a_evBoxOk 2 ⟨1571, 1575, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_240 :
    m9t07q_03a_evBoxOk 2 ⟨1575, 1579, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_241 :
    m9t07q_03a_evBoxOk 2 ⟨1579, 1583, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_242 :
    m9t07q_03a_evBoxOk 2 ⟨1583, 1587, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_243 :
    m9t07q_03a_evBoxOk 2 ⟨1587, 1591, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_244 :
    m9t07q_03a_evBoxOk 2 ⟨1591, 1595, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_245 :
    m9t07q_03a_evBoxOk 2 ⟨1595, 1599, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_246 :
    m9t07q_03a_evBoxOk 2 ⟨1599, 1607, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_247 :
    m9t07q_03a_evBoxOk 2 ⟨1607, 1615, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_248 :
    m9t07q_03a_evBoxOk 2 ⟨1615, 1623, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_249 :
    m9t07q_03a_evBoxOk 2 ⟨1623, 1631, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_250 :
    m9t07q_03a_evBoxOk 2 ⟨1631, 1639, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_251 :
    m9t07q_03a_evBoxOk 2 ⟨1639, 1647, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_252 :
    m9t07q_03a_evBoxOk 2 ⟨1647, 1655, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_253 :
    m9t07q_03a_evBoxOk 2 ⟨1655, 1663, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_254 :
    m9t07q_03a_evBoxOk 2 ⟨1663, 1671, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_255 :
    m9t07q_03a_evBoxOk 2 ⟨1671, 1679, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_256 :
    m9t07q_03a_evBoxOk 2 ⟨1679, 1687, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_257 :
    m9t07q_03a_evBoxOk 2 ⟨1687, 1695, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_258 :
    m9t07q_03a_evBoxOk 2 ⟨1695, 1703, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_259 :
    m9t07q_03a_evBoxOk 2 ⟨1703, 1711, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_260 :
    m9t07q_03a_evBoxOk 2 ⟨1711, 1719, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_261 :
    m9t07q_03a_evBoxOk 2 ⟨1719, 1727, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_262 :
    m9t07q_03a_evBoxOk 2 ⟨1727, 1735, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_263 :
    m9t07q_03a_evBoxOk 2 ⟨1735, 1743, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_264 :
    m9t07q_03a_evBoxOk 2 ⟨1743, 1751, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_265 :
    m9t07q_03a_evBoxOk 2 ⟨1751, 1759, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_266 :
    m9t07q_03a_evBoxOk 2 ⟨1759, 1767, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_267 :
    m9t07q_03a_evBoxOk 2 ⟨1767, 1775, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_268 :
    m9t07q_03a_evBoxOk 2 ⟨1775, 1783, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_269 :
    m9t07q_03a_evBoxOk 2 ⟨1783, 1791, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_270 :
    m9t07q_03a_evBoxOk 2 ⟨1791, 1799, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_271 :
    m9t07q_03a_evBoxOk 2 ⟨1799, 1807, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_272 :
    m9t07q_03a_evBoxOk 2 ⟨1807, 1815, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_273 :
    m9t07q_03a_evBoxOk 2 ⟨1815, 1823, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_274 :
    m9t07q_03a_evBoxOk 2 ⟨1823, 1839, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_275 :
    m9t07q_03a_evBoxOk 2 ⟨1839, 1855, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_276 :
    m9t07q_03a_evBoxOk 2 ⟨1855, 1871, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_277 :
    m9t07q_03a_evBoxOk 2 ⟨1871, 1887, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_278 :
    m9t07q_03a_evBoxOk 2 ⟨1887, 1903, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_279 :
    m9t07q_03a_evBoxOk 2 ⟨1903, 1919, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_280 :
    m9t07q_03a_evBoxOk 2 ⟨1919, 1935, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_281 :
    m9t07q_03a_evBoxOk 2 ⟨1935, 1951, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_282 :
    m9t07q_03a_evBoxOk 2 ⟨1951, 1967, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_283 :
    m9t07q_03a_evBoxOk 2 ⟨1967, 1983, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_284 :
    m9t07q_03a_evBoxOk 2 ⟨1983, 1999, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_285 :
    m9t07q_03a_evBoxOk 2 ⟨1999, 2015, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_286 :
    m9t07q_03a_evBoxOk 2 ⟨2015, 2023, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_287 :
    m9t07q_03a_evBoxOk 2 ⟨2023, 2031, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_288 :
    m9t07q_03a_evBoxOk 2 ⟨2031, 2039, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_289 :
    m9t07q_03a_evBoxOk 2 ⟨2039, 2047, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_290 :
    m9t07q_03a_evBoxOk 2 ⟨2047, 2055, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_291 :
    m9t07q_03a_evBoxOk 2 ⟨2055, 2063, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_292 :
    m9t07q_03a_evBoxOk 2 ⟨2063, 2071, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_293 :
    m9t07q_03a_evBoxOk 2 ⟨2071, 2079, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_294 :
    m9t07q_03a_evBoxOk 2 ⟨2079, 2087, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_295 :
    m9t07q_03a_evBoxOk 2 ⟨2087, 2095, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_296 :
    m9t07q_03a_evBoxOk 2 ⟨2095, 2103, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_297 :
    m9t07q_03a_evBoxOk 2 ⟨2103, 2111, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_298 :
    m9t07q_03a_evBoxOk 2 ⟨2111, 2119, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_299 :
    m9t07q_03a_evBoxOk 2 ⟨2119, 2127, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_300 :
    m9t07q_03a_evBoxOk 2 ⟨2127, 2135, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_301 :
    m9t07q_03a_evBoxOk 2 ⟨2135, 2143, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_302 :
    m9t07q_03a_evBoxOk 2 ⟨2143, 2151, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_303 :
    m9t07q_03a_evBoxOk 2 ⟨2151, 2159, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_304 :
    m9t07q_03a_evBoxOk 2 ⟨2159, 2167, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_305 :
    m9t07q_03a_evBoxOk 2 ⟨2167, 2175, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_306 :
    m9t07q_03a_evBoxOk 2 ⟨2175, 2183, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_307 :
    m9t07q_03a_evBoxOk 2 ⟨2183, 2191, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_308 :
    m9t07q_03a_evBoxOk 2 ⟨2191, 2199, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_309 :
    m9t07q_03a_evBoxOk 2 ⟨2199, 2207, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_310 :
    m9t07q_03a_evBoxOk 2 ⟨2207, 2215, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_311 :
    m9t07q_03a_evBoxOk 2 ⟨2215, 2223, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_312 :
    m9t07q_03a_evBoxOk 2 ⟨2223, 2231, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_313 :
    m9t07q_03a_evBoxOk 2 ⟨2231, 2239, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_314 :
    m9t07q_03a_evBoxOk 2 ⟨2239, 2247, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_315 :
    m9t07q_03a_evBoxOk 2 ⟨2247, 2255, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_316 :
    m9t07q_03a_evBoxOk 2 ⟨2255, 2263, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_317 :
    m9t07q_03a_evBoxOk 2 ⟨2263, 2271, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_318 :
    m9t07q_03a_evBoxOk 2 ⟨2271, 2279, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_319 :
    m9t07q_03a_evBoxOk 2 ⟨2279, 2287, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_320 :
    m9t07q_03a_evBoxOk 2 ⟨2287, 2295, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_321 :
    m9t07q_03a_evBoxOk 2 ⟨2295, 2303, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_322 :
    m9t07q_03a_evBoxOk 2 ⟨2303, 2311, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_323 :
    m9t07q_03a_evBoxOk 2 ⟨2311, 2319, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_324 :
    m9t07q_03a_evBoxOk 2 ⟨2319, 2327, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_325 :
    m9t07q_03a_evBoxOk 2 ⟨2327, 2335, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_326 :
    m9t07q_03a_evBoxOk 2 ⟨2335, 2343, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_327 :
    m9t07q_03a_evBoxOk 2 ⟨2343, 2351, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_328 :
    m9t07q_03a_evBoxOk 2 ⟨2351, 2359, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_329 :
    m9t07q_03a_evBoxOk 2 ⟨2359, 2367, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_330 :
    m9t07q_03a_evBoxOk 2 ⟨2367, 2375, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_331 :
    m9t07q_03a_evBoxOk 2 ⟨2375, 2383, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_332 :
    m9t07q_03a_evBoxOk 2 ⟨2383, 2391, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_333 :
    m9t07q_03a_evBoxOk 2 ⟨2391, 2399, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_334 :
    m9t07q_03a_evBoxOk 2 ⟨2399, 2407, 256, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_335 :
    m9t07q_03a_evBoxOk 2 ⟨2407, 2411, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_336 :
    m9t07q_03a_evBoxOk 2 ⟨2411, 2415, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_337 :
    m9t07q_03a_evBoxOk 2 ⟨2415, 2419, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_338 :
    m9t07q_03a_evBoxOk 2 ⟨2419, 2423, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_339 :
    m9t07q_03a_evBoxOk 2 ⟨2423, 2427, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_340 :
    m9t07q_03a_evBoxOk 2 ⟨2427, 2431, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_341 :
    m9t07q_03a_evBoxOk 2 ⟨2431, 2435, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_342 :
    m9t07q_03a_evBoxOk 2 ⟨2435, 2439, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_343 :
    m9t07q_03a_evBoxOk 2 ⟨2439, 2443, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_344 :
    m9t07q_03a_evBoxOk 2 ⟨2443, 2447, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_345 :
    m9t07q_03a_evBoxOk 2 ⟨2447, 2451, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_346 :
    m9t07q_03a_evBoxOk 2 ⟨2451, 2455, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_347 :
    m9t07q_03a_evBoxOk 2 ⟨2455, 2459, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_348 :
    m9t07q_03a_evBoxOk 2 ⟨2459, 2463, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_349 :
    m9t07q_03a_evBoxOk 2 ⟨2463, 2467, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_350 :
    m9t07q_03a_evBoxOk 2 ⟨2467, 2471, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_351 :
    m9t07q_03a_evBoxOk 2 ⟨2471, 2475, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_352 :
    m9t07q_03a_evBoxOk 2 ⟨2475, 2479, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_353 :
    m9t07q_03a_evBoxOk 2 ⟨2479, 2483, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_354 :
    m9t07q_03a_evBoxOk 2 ⟨2483, 2487, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_355 :
    m9t07q_03a_evBoxOk 2 ⟨2487, 2491, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_356 :
    m9t07q_03a_evBoxOk 2 ⟨2491, 2495, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_357 :
    m9t07q_03a_evBoxOk 2 ⟨2495, 2499, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_358 :
    m9t07q_03a_evBoxOk 2 ⟨2499, 2503, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_359 :
    m9t07q_03a_evBoxOk 2 ⟨2503, 2507, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_360 :
    m9t07q_03a_evBoxOk 2 ⟨2507, 2511, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_361 :
    m9t07q_03a_evBoxOk 2 ⟨2511, 2515, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_362 :
    m9t07q_03a_evBoxOk 2 ⟨2515, 2519, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_363 :
    m9t07q_03a_evBoxOk 2 ⟨2519, 2523, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_364 :
    m9t07q_03a_evBoxOk 2 ⟨2523, 2527, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_365 :
    m9t07q_03a_evBoxOk 2 ⟨2527, 2531, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_366 :
    m9t07q_03a_evBoxOk 2 ⟨2531, 2535, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_367 :
    m9t07q_03a_evBoxOk 2 ⟨2535, 2539, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_368 :
    m9t07q_03a_evBoxOk 2 ⟨2539, 2543, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_369 :
    m9t07q_03a_evBoxOk 2 ⟨2543, 2547, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_370 :
    m9t07q_03a_evBoxOk 2 ⟨2547, 2551, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_371 :
    m9t07q_03a_evBoxOk 2 ⟨2551, 2555, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_372 :
    m9t07q_03a_evBoxOk 2 ⟨2555, 2559, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_373 :
    m9t07q_03a_evBoxOk 2 ⟨2559, 2563, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_374 :
    m9t07q_03a_evBoxOk 2 ⟨2563, 2567, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_375 :
    m9t07q_03a_evBoxOk 2 ⟨2567, 2571, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_376 :
    m9t07q_03a_evBoxOk 2 ⟨2571, 2575, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_377 :
    m9t07q_03a_evBoxOk 2 ⟨2575, 2579, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_378 :
    m9t07q_03a_evBoxOk 2 ⟨2579, 2583, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_379 :
    m9t07q_03a_evBoxOk 2 ⟨2583, 2587, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_380 :
    m9t07q_03a_evBoxOk 2 ⟨2587, 2591, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_381 :
    m9t07q_03a_evBoxOk 2 ⟨2591, 2595, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_382 :
    m9t07q_03a_evBoxOk 2 ⟨2595, 2599, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_383 :
    m9t07q_03a_evBoxOk 2 ⟨2599, 2603, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_384 :
    m9t07q_03a_evBoxOk 2 ⟨2603, 2607, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_385 :
    m9t07q_03a_evBoxOk 2 ⟨2607, 2615, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_386 :
    m9t07q_03a_evBoxOk 2 ⟨2615, 2623, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_387 :
    m9t07q_03a_evBoxOk 2 ⟨2623, 2631, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_388 :
    m9t07q_03a_evBoxOk 2 ⟨2631, 2639, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_389 :
    m9t07q_03a_evBoxOk 2 ⟨2639, 2647, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_390 :
    m9t07q_03a_evBoxOk 2 ⟨2647, 2655, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_391 :
    m9t07q_03a_evBoxOk 2 ⟨2655, 2663, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_392 :
    m9t07q_03a_evBoxOk 2 ⟨2663, 2671, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_393 :
    m9t07q_03a_evBoxOk 2 ⟨2671, 2679, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_394 :
    m9t07q_03a_evBoxOk 2 ⟨2679, 2687, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_395 :
    m9t07q_03a_evBoxOk 2 ⟨2687, 2695, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_396 :
    m9t07q_03a_evBoxOk 2 ⟨2695, 2703, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_397 :
    m9t07q_03a_evBoxOk 2 ⟨2703, 2711, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_398 :
    m9t07q_03a_evBoxOk 2 ⟨2711, 2719, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_399 :
    m9t07q_03a_evBoxOk 2 ⟨2719, 2727, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_400 :
    m9t07q_03a_evBoxOk 2 ⟨2727, 2735, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_401 :
    m9t07q_03a_evBoxOk 2 ⟨2735, 2743, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_402 :
    m9t07q_03a_evBoxOk 2 ⟨2743, 2751, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_403 :
    m9t07q_03a_evBoxOk 2 ⟨2751, 2759, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_404 :
    m9t07q_03a_evBoxOk 2 ⟨2759, 2767, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_405 :
    m9t07q_03a_evBoxOk 2 ⟨2767, 2775, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_406 :
    m9t07q_03a_evBoxOk 2 ⟨2775, 2783, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_407 :
    m9t07q_03a_evBoxOk 2 ⟨2783, 2791, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_408 :
    m9t07q_03a_evBoxOk 2 ⟨2791, 2799, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_409 :
    m9t07q_03a_evBoxOk 2 ⟨2799, 2807, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_410 :
    m9t07q_03a_evBoxOk 2 ⟨2807, 2815, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_411 :
    m9t07q_03a_evBoxOk 2 ⟨2815, 2831, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_412 :
    m9t07q_03a_evBoxOk 2 ⟨2831, 2847, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_413 :
    m9t07q_03a_evBoxOk 2 ⟨2847, 2863, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_414 :
    m9t07q_03a_evBoxOk 2 ⟨2863, 2879, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_415 :
    m9t07q_03a_evBoxOk 2 ⟨2879, 2895, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_416 :
    m9t07q_03a_evBoxOk 2 ⟨2895, 2911, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_417 :
    m9t07q_03a_evBoxOk 2 ⟨2911, 2927, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_418 :
    m9t07q_03a_evBoxOk 2 ⟨2927, 2943, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_419 :
    m9t07q_03a_evBoxOk 2 ⟨2943, 2959, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_420 :
    m9t07q_03a_evBoxOk 2 ⟨2959, 2975, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_421 :
    m9t07q_03a_evBoxOk 2 ⟨2975, 2991, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_422 :
    m9t07q_03a_evBoxOk 2 ⟨2991, 3007, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_423 :
    m9t07q_03a_evBoxOk 2 ⟨3007, 3023, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_424 :
    m9t07q_03a_evBoxOk 2 ⟨3023, 3039, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_425 :
    m9t07q_03a_evBoxOk 2 ⟨3039, 3055, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_426 :
    m9t07q_03a_evBoxOk 2 ⟨3055, 3071, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_427 :
    m9t07q_03a_evBoxOk 2 ⟨3071, 3087, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_428 :
    m9t07q_03a_evBoxOk 2 ⟨3087, 3103, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_429 :
    m9t07q_03a_evBoxOk 2 ⟨3103, 3119, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_430 :
    m9t07q_03a_evBoxOk 2 ⟨3119, 3135, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_431 :
    m9t07q_03a_evBoxOk 2 ⟨3135, 3151, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_432 :
    m9t07q_03a_evBoxOk 2 ⟨3151, 3167, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_433 :
    m9t07q_03a_evBoxOk 2 ⟨3167, 3183, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_434 :
    m9t07q_03a_evBoxOk 2 ⟨3183, 3215, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_435 :
    m9t07q_03a_evBoxOk 2 ⟨3215, 3247, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_436 :
    m9t07q_03a_evBoxOk 2 ⟨3247, 3279, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_437 :
    m9t07q_03a_evBoxOk 2 ⟨3279, 3311, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_438 :
    m9t07q_03a_evBoxOk 2 ⟨3311, 3343, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_439 :
    m9t07q_03a_evBoxOk 2 ⟨3343, 3375, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_440 :
    m9t07q_03a_evBoxOk 2 ⟨3375, 3407, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_441 :
    m9t07q_03a_evBoxOk 2 ⟨3407, 3439, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_442 :
    m9t07q_03a_evBoxOk 2 ⟨3439, 3471, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_443 :
    m9t07q_03a_evBoxOk 2 ⟨3471, 3503, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_444 :
    m9t07q_03a_evBoxOk 2 ⟨3503, 3535, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_445 :
    m9t07q_03a_evBoxOk 2 ⟨3535, 3567, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_446 :
    m9t07q_03a_evBoxOk 2 ⟨3567, 3599, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_447 :
    m9t07q_03a_evBoxOk 2 ⟨3599, 3631, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_448 :
    m9t07q_03a_evBoxOk 2 ⟨3631, 3663, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_449 :
    m9t07q_03a_evBoxOk 2 ⟨3663, 3695, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_450 :
    m9t07q_03a_evBoxOk 2 ⟨3695, 3727, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_451 :
    m9t07q_03a_evBoxOk 2 ⟨3727, 3759, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_452 :
    m9t07q_03a_evBoxOk 2 ⟨3759, 3823, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_453 :
    m9t07q_03a_evBoxOk 2 ⟨3823, 3887, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_454 :
    m9t07q_03a_evBoxOk 2 ⟨3887, 3951, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_455 :
    m9t07q_03a_evBoxOk 2 ⟨3951, 4015, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_456 :
    m9t07q_03a_evBoxOk 2 ⟨4015, 4079, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_457 :
    m9t07q_03a_evBoxOk 2 ⟨4079, 4143, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_458 :
    m9t07q_03a_evBoxOk 2 ⟨4143, 4207, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_459 :
    m9t07q_03a_evBoxOk 2 ⟨4207, 4271, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_460 :
    m9t07q_03a_evBoxOk 2 ⟨4271, 4335, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_461 :
    m9t07q_03a_evBoxOk 2 ⟨4335, 4399, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_462 :
    m9t07q_03a_evBoxOk 2 ⟨4399, 4463, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_463 :
    m9t07q_03a_evBoxOk 2 ⟨4463, 4527, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_464 :
    m9t07q_03a_evBoxOk 2 ⟨4527, 4591, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_465 :
    m9t07q_03a_evBoxOk 2 ⟨4591, 4655, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_466 :
    m9t07q_03a_evBoxOk 2 ⟨4655, 4719, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_467 :
    m9t07q_03a_evBoxOk 2 ⟨4719, 4847, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_468 :
    m9t07q_03a_evBoxOk 2 ⟨4847, 4975, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_469 :
    m9t07q_03a_evBoxOk 2 ⟨4975, 5103, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_470 :
    m9t07q_03a_evBoxOk 2 ⟨5103, 5231, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_471 :
    m9t07q_03a_evBoxOk 2 ⟨5231, 5359, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_472 :
    m9t07q_03a_evBoxOk 2 ⟨5359, 5487, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_473 :
    m9t07q_03a_evBoxOk 2 ⟨5487, 5615, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_474 :
    m9t07q_03a_evBoxOk 2 ⟨5615, 5743, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_475 :
    m9t07q_03a_evBoxOk 2 ⟨5743, 5871, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_476 :
    m9t07q_03a_evBoxOk 2 ⟨5871, 5999, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_477 :
    m9t07q_03a_evBoxOk 2 ⟨5999, 6127, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_478 :
    m9t07q_03a_evBoxOk 2 ⟨6127, 6255, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_479 :
    m9t07q_03a_evBoxOk 2 ⟨6255, 6383, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_480 :
    m9t07q_03a_evBoxOk 2 ⟨6383, 6639, 256, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_481 :
    m9t07q_03a_evBoxOk 2 ⟨6639, 6895, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_482 :
    m9t07q_03a_evBoxOk 2 ⟨6895, 7151, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_483 :
    m9t07q_03a_evBoxOk 2 ⟨7151, 7407, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_484 :
    m9t07q_03a_evBoxOk 2 ⟨7407, 7663, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_485 :
    m9t07q_03a_evBoxOk 2 ⟨7663, 7919, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_486 :
    m9t07q_03a_evBoxOk 2 ⟨7919, 8175, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_487 :
    m9t07q_03a_evBoxOk 2 ⟨8175, 8431, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_488 :
    m9t07q_03a_evBoxOk 2 ⟨8431, 8687, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_489 :
    m9t07q_03a_evBoxOk 2 ⟨8687, 8943, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_490 :
    m9t07q_03a_evBoxOk 2 ⟨8943, 9199, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_491 :
    m9t07q_03a_evBoxOk 2 ⟨9199, 9455, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_492 :
    m9t07q_03a_evBoxOk 2 ⟨9455, 9711, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_493 :
    m9t07q_03a_evBoxOk 2 ⟨9711, 9967, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_494 :
    m9t07q_03a_evBoxOk 2 ⟨9967, 10223, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_495 :
    m9t07q_03a_evBoxOk 2 ⟨10223, 10735, 256, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_496 :
    m9t07q_03a_evBoxOk 2 ⟨10735, 11247, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_497 :
    m9t07q_03a_evBoxOk 2 ⟨11247, 11759, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_498 :
    m9t07q_03a_evBoxOk 2 ⟨11759, 12288, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev2_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      2 48 1
      551 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      2 48 1
      3 1 (m9t07q_03a_ev2_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_59 <|
  hr
private theorem m9t07q_03a_ev2_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      2 48 1
      313 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      2 48 1
      551 128 (m9t07q_03a_ev2_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_119 <|
  hr
private theorem m9t07q_03a_ev2_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      2 48 1
      716 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      2 48 1
      313 64 (m9t07q_03a_ev2_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_179 <|
  hr
private theorem m9t07q_03a_ev2_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      2 48 1
      1575 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      2 48 1
      716 128 (m9t07q_03a_ev2_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_239 <|
  hr
private theorem m9t07q_03a_ev2_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      2 48 1
      2127 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      2 48 1
      1575 256 (m9t07q_03a_ev2_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_299 <|
  hr
private theorem m9t07q_03a_ev2_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      2 48 1
      2507 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      2 48 1
      2127 256 (m9t07q_03a_ev2_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_359 <|
  hr
private theorem m9t07q_03a_ev2_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      2 48 1
      2959 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      2 48 1
      2507 256 (m9t07q_03a_ev2_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_419 <|
  hr
private theorem m9t07q_03a_ev2_ok_s7 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      2 48 1
      6383 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      2 48 1
      2959 256 (m9t07q_03a_ev2_boxes_c7 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_465 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_466 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_467 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_468 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_469 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_470 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_471 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_472 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_473 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_474 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_475 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_476 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_477 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_478 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_479 <|
  hr
private theorem m9t07q_03a_ev2_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      2 48 1
      6383 256 m9t07q_03a_ev2_boxes_c8 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_480 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_481 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_482 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_483 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_484 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_485 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_486 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_487 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_488 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_489 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_490 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_491 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_492 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_493 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_494 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_495 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_496 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_497 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev2_498 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t07q_03a_ev2_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      2 48 1
      3 1 m9t07q_03a_ev2_boxes = true :=
  m9t07q_03a_ev2_ok_s0 <|
  m9t07q_03a_ev2_ok_s1 <|
  m9t07q_03a_ev2_ok_s2 <|
  m9t07q_03a_ev2_ok_s3 <|
  m9t07q_03a_ev2_ok_s4 <|
  m9t07q_03a_ev2_ok_s5 <|
  m9t07q_03a_ev2_ok_s6 <|
  m9t07q_03a_ev2_ok_s7 <|
  m9t07q_03a_ev2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
