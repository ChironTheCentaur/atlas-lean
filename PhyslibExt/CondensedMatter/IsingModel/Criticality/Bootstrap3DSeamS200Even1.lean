/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Core

/-!
# Mixed Even Chunk 1 for `[0.5145,0.515]x[1.3695,1.37075]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `sms2_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms2_00_ev2_0 :
    sms2_00_evBoxOk 2 ⟨384, 385, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_1 :
    sms2_00_evBoxOk 2 ⟨385, 387, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_2 :
    sms2_00_evBoxOk 2 ⟨387, 389, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_3 :
    sms2_00_evBoxOk 2 ⟨389, 391, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_4 :
    sms2_00_evBoxOk 2 ⟨391, 393, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_5 :
    sms2_00_evBoxOk 2 ⟨393, 395, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_6 :
    sms2_00_evBoxOk 2 ⟨395, 397, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_7 :
    sms2_00_evBoxOk 2 ⟨397, 399, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_8 :
    sms2_00_evBoxOk 2 ⟨399, 401, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_9 :
    sms2_00_evBoxOk 2 ⟨401, 403, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_10 :
    sms2_00_evBoxOk 2 ⟨403, 405, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_11 :
    sms2_00_evBoxOk 2 ⟨405, 407, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_12 :
    sms2_00_evBoxOk 2 ⟨407, 409, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_13 :
    sms2_00_evBoxOk 2 ⟨409, 411, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_14 :
    sms2_00_evBoxOk 2 ⟨411, 413, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_15 :
    sms2_00_evBoxOk 2 ⟨413, 415, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_16 :
    sms2_00_evBoxOk 2 ⟨415, 417, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_17 :
    sms2_00_evBoxOk 2 ⟨417, 419, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_18 :
    sms2_00_evBoxOk 2 ⟨419, 421, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_19 :
    sms2_00_evBoxOk 2 ⟨421, 423, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_20 :
    sms2_00_evBoxOk 2 ⟨423, 425, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_21 :
    sms2_00_evBoxOk 2 ⟨425, 427, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_22 :
    sms2_00_evBoxOk 2 ⟨427, 429, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_23 :
    sms2_00_evBoxOk 2 ⟨429, 431, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_24 :
    sms2_00_evBoxOk 2 ⟨431, 433, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_25 :
    sms2_00_evBoxOk 2 ⟨433, 435, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_26 :
    sms2_00_evBoxOk 2 ⟨435, 437, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_27 :
    sms2_00_evBoxOk 2 ⟨437, 439, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_28 :
    sms2_00_evBoxOk 2 ⟨439, 441, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_29 :
    sms2_00_evBoxOk 2 ⟨441, 443, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_30 :
    sms2_00_evBoxOk 2 ⟨443, 445, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_31 :
    sms2_00_evBoxOk 2 ⟨445, 447, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_32 :
    sms2_00_evBoxOk 2 ⟨447, 449, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_33 :
    sms2_00_evBoxOk 2 ⟨449, 451, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_34 :
    sms2_00_evBoxOk 2 ⟨451, 453, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_35 :
    sms2_00_evBoxOk 2 ⟨453, 455, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_36 :
    sms2_00_evBoxOk 2 ⟨455, 457, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_37 :
    sms2_00_evBoxOk 2 ⟨457, 459, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_38 :
    sms2_00_evBoxOk 2 ⟨459, 461, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_39 :
    sms2_00_evBoxOk 2 ⟨461, 463, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_40 :
    sms2_00_evBoxOk 2 ⟨463, 465, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_41 :
    sms2_00_evBoxOk 2 ⟨465, 467, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_42 :
    sms2_00_evBoxOk 2 ⟨467, 469, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_43 :
    sms2_00_evBoxOk 2 ⟨469, 471, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_44 :
    sms2_00_evBoxOk 2 ⟨471, 473, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_45 :
    sms2_00_evBoxOk 2 ⟨473, 475, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_46 :
    sms2_00_evBoxOk 2 ⟨475, 477, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_47 :
    sms2_00_evBoxOk 2 ⟨477, 479, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_48 :
    sms2_00_evBoxOk 2 ⟨479, 481, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_49 :
    sms2_00_evBoxOk 2 ⟨481, 483, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_50 :
    sms2_00_evBoxOk 2 ⟨483, 485, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_51 :
    sms2_00_evBoxOk 2 ⟨485, 487, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_52 :
    sms2_00_evBoxOk 2 ⟨487, 489, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_53 :
    sms2_00_evBoxOk 2 ⟨489, 491, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_54 :
    sms2_00_evBoxOk 2 ⟨491, 493, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_55 :
    sms2_00_evBoxOk 2 ⟨493, 495, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_56 :
    sms2_00_evBoxOk 2 ⟨495, 497, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_57 :
    sms2_00_evBoxOk 2 ⟨497, 499, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_58 :
    sms2_00_evBoxOk 2 ⟨499, 501, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_59 :
    sms2_00_evBoxOk 2 ⟨501, 503, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_60 :
    sms2_00_evBoxOk 2 ⟨503, 505, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_61 :
    sms2_00_evBoxOk 2 ⟨505, 507, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_62 :
    sms2_00_evBoxOk 2 ⟨507, 509, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_63 :
    sms2_00_evBoxOk 2 ⟨509, 511, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_64 :
    sms2_00_evBoxOk 2 ⟨511, 513, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_65 :
    sms2_00_evBoxOk 2 ⟨513, 515, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_66 :
    sms2_00_evBoxOk 2 ⟨515, 517, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_67 :
    sms2_00_evBoxOk 2 ⟨517, 519, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_68 :
    sms2_00_evBoxOk 2 ⟨519, 521, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_69 :
    sms2_00_evBoxOk 2 ⟨521, 523, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_70 :
    sms2_00_evBoxOk 2 ⟨523, 525, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_71 :
    sms2_00_evBoxOk 2 ⟨525, 527, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_72 :
    sms2_00_evBoxOk 2 ⟨527, 529, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_73 :
    sms2_00_evBoxOk 2 ⟨529, 531, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_74 :
    sms2_00_evBoxOk 2 ⟨531, 533, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_75 :
    sms2_00_evBoxOk 2 ⟨533, 535, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_76 :
    sms2_00_evBoxOk 2 ⟨535, 537, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_77 :
    sms2_00_evBoxOk 2 ⟨537, 539, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_78 :
    sms2_00_evBoxOk 2 ⟨539, 541, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_79 :
    sms2_00_evBoxOk 2 ⟨541, 543, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_80 :
    sms2_00_evBoxOk 2 ⟨543, 545, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_81 :
    sms2_00_evBoxOk 2 ⟨545, 547, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_82 :
    sms2_00_evBoxOk 2 ⟨547, 549, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_83 :
    sms2_00_evBoxOk 2 ⟨549, 551, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_84 :
    sms2_00_evBoxOk 2 ⟨551, 553, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_85 :
    sms2_00_evBoxOk 2 ⟨553, 555, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_86 :
    sms2_00_evBoxOk 2 ⟨555, 557, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_87 :
    sms2_00_evBoxOk 2 ⟨557, 559, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_88 :
    sms2_00_evBoxOk 2 ⟨559, 561, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_89 :
    sms2_00_evBoxOk 2 ⟨561, 563, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_90 :
    sms2_00_evBoxOk 2 ⟨563, 565, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_91 :
    sms2_00_evBoxOk 2 ⟨565, 567, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_92 :
    sms2_00_evBoxOk 2 ⟨567, 569, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_93 :
    sms2_00_evBoxOk 2 ⟨569, 571, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_94 :
    sms2_00_evBoxOk 2 ⟨571, 573, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_95 :
    sms2_00_evBoxOk 2 ⟨573, 575, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_96 :
    sms2_00_evBoxOk 2 ⟨575, 577, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_97 :
    sms2_00_evBoxOk 2 ⟨577, 579, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_98 :
    sms2_00_evBoxOk 2 ⟨579, 581, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_99 :
    sms2_00_evBoxOk 2 ⟨581, 583, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_100 :
    sms2_00_evBoxOk 2 ⟨583, 585, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_101 :
    sms2_00_evBoxOk 2 ⟨585, 587, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_102 :
    sms2_00_evBoxOk 2 ⟨587, 589, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_103 :
    sms2_00_evBoxOk 2 ⟨589, 591, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_104 :
    sms2_00_evBoxOk 2 ⟨591, 593, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_105 :
    sms2_00_evBoxOk 2 ⟨593, 595, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_106 :
    sms2_00_evBoxOk 2 ⟨595, 599, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_107 :
    sms2_00_evBoxOk 2 ⟨599, 603, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_108 :
    sms2_00_evBoxOk 2 ⟨603, 607, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_109 :
    sms2_00_evBoxOk 2 ⟨607, 611, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_110 :
    sms2_00_evBoxOk 2 ⟨611, 615, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_111 :
    sms2_00_evBoxOk 2 ⟨615, 619, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_112 :
    sms2_00_evBoxOk 2 ⟨619, 623, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_113 :
    sms2_00_evBoxOk 2 ⟨623, 625, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_114 :
    sms2_00_evBoxOk 2 ⟨625, 627, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_115 :
    sms2_00_evBoxOk 2 ⟨627, 629, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_116 :
    sms2_00_evBoxOk 2 ⟨629, 631, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_117 :
    sms2_00_evBoxOk 2 ⟨631, 633, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_118 :
    sms2_00_evBoxOk 2 ⟨633, 635, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_119 :
    sms2_00_evBoxOk 2 ⟨635, 637, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_120 :
    sms2_00_evBoxOk 2 ⟨637, 639, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_121 :
    sms2_00_evBoxOk 2 ⟨639, 641, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_122 :
    sms2_00_evBoxOk 2 ⟨641, 643, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_123 :
    sms2_00_evBoxOk 2 ⟨643, 645, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_124 :
    sms2_00_evBoxOk 2 ⟨645, 647, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_125 :
    sms2_00_evBoxOk 2 ⟨647, 649, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_126 :
    sms2_00_evBoxOk 2 ⟨649, 651, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_127 :
    sms2_00_evBoxOk 2 ⟨651, 653, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_128 :
    sms2_00_evBoxOk 2 ⟨653, 655, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_129 :
    sms2_00_evBoxOk 2 ⟨655, 657, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_130 :
    sms2_00_evBoxOk 2 ⟨657, 659, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_131 :
    sms2_00_evBoxOk 2 ⟨659, 661, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_132 :
    sms2_00_evBoxOk 2 ⟨661, 663, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_133 :
    sms2_00_evBoxOk 2 ⟨663, 665, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_134 :
    sms2_00_evBoxOk 2 ⟨665, 667, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_135 :
    sms2_00_evBoxOk 2 ⟨667, 669, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_136 :
    sms2_00_evBoxOk 2 ⟨669, 671, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_137 :
    sms2_00_evBoxOk 2 ⟨671, 673, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_138 :
    sms2_00_evBoxOk 2 ⟨673, 675, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_139 :
    sms2_00_evBoxOk 2 ⟨675, 677, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_140 :
    sms2_00_evBoxOk 2 ⟨677, 679, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_141 :
    sms2_00_evBoxOk 2 ⟨679, 681, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_142 :
    sms2_00_evBoxOk 2 ⟨681, 683, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_143 :
    sms2_00_evBoxOk 2 ⟨683, 685, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_144 :
    sms2_00_evBoxOk 2 ⟨685, 687, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_145 :
    sms2_00_evBoxOk 2 ⟨687, 688, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_146 :
    sms2_00_evBoxOk 2 ⟨688, 689, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_147 :
    sms2_00_evBoxOk 2 ⟨689, 690, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_148 :
    sms2_00_evBoxOk 2 ⟨690, 691, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_149 :
    sms2_00_evBoxOk 2 ⟨691, 692, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_150 :
    sms2_00_evBoxOk 2 ⟨692, 693, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_151 :
    sms2_00_evBoxOk 2 ⟨693, 694, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_152 :
    sms2_00_evBoxOk 2 ⟨694, 695, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_153 :
    sms2_00_evBoxOk 2 ⟨695, 696, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_154 :
    sms2_00_evBoxOk 2 ⟨696, 697, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_155 :
    sms2_00_evBoxOk 2 ⟨697, 698, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_156 :
    sms2_00_evBoxOk 2 ⟨698, 699, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_157 :
    sms2_00_evBoxOk 2 ⟨699, 700, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_158 :
    sms2_00_evBoxOk 2 ⟨700, 701, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_159 :
    sms2_00_evBoxOk 2 ⟨701, 702, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_160 :
    sms2_00_evBoxOk 2 ⟨702, 703, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_161 :
    sms2_00_evBoxOk 2 ⟨703, 704, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_162 :
    sms2_00_evBoxOk 2 ⟨704, 705, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_163 :
    sms2_00_evBoxOk 2 ⟨705, 706, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_164 :
    sms2_00_evBoxOk 2 ⟨706, 707, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_165 :
    sms2_00_evBoxOk 2 ⟨707, 708, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_166 :
    sms2_00_evBoxOk 2 ⟨708, 709, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_167 :
    sms2_00_evBoxOk 2 ⟨709, 710, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_168 :
    sms2_00_evBoxOk 2 ⟨710, 711, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_169 :
    sms2_00_evBoxOk 2 ⟨711, 712, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_170 :
    sms2_00_evBoxOk 2 ⟨712, 713, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_171 :
    sms2_00_evBoxOk 2 ⟨713, 714, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_172 :
    sms2_00_evBoxOk 2 ⟨714, 715, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_173 :
    sms2_00_evBoxOk 2 ⟨715, 716, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_174 :
    sms2_00_evBoxOk 2 ⟨716, 717, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_175 :
    sms2_00_evBoxOk 2 ⟨717, 718, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_176 :
    sms2_00_evBoxOk 2 ⟨718, 719, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_177 :
    sms2_00_evBoxOk 2 ⟨719, 720, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_178 :
    sms2_00_evBoxOk 2 ⟨720, 721, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_179 :
    sms2_00_evBoxOk 2 ⟨721, 722, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_180 :
    sms2_00_evBoxOk 2 ⟨722, 723, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_181 :
    sms2_00_evBoxOk 2 ⟨723, 724, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_182 :
    sms2_00_evBoxOk 2 ⟨724, 725, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_183 :
    sms2_00_evBoxOk 2 ⟨725, 726, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_184 :
    sms2_00_evBoxOk 2 ⟨726, 727, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_185 :
    sms2_00_evBoxOk 2 ⟨727, 728, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_186 :
    sms2_00_evBoxOk 2 ⟨364, 365, 64, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_187 :
    sms2_00_evBoxOk 2 ⟨365, 366, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_188 :
    sms2_00_evBoxOk 2 ⟨366, 367, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_189 :
    sms2_00_evBoxOk 2 ⟨367, 368, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_190 :
    sms2_00_evBoxOk 2 ⟨368, 369, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_191 :
    sms2_00_evBoxOk 2 ⟨369, 370, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_192 :
    sms2_00_evBoxOk 2 ⟨370, 371, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_193 :
    sms2_00_evBoxOk 2 ⟨371, 372, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_194 :
    sms2_00_evBoxOk 2 ⟨372, 373, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_195 :
    sms2_00_evBoxOk 2 ⟨373, 374, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_196 :
    sms2_00_evBoxOk 2 ⟨374, 375, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_197 :
    sms2_00_evBoxOk 2 ⟨375, 376, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_198 :
    sms2_00_evBoxOk 2 ⟨376, 377, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_199 :
    sms2_00_evBoxOk 2 ⟨377, 378, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_200 :
    sms2_00_evBoxOk 2 ⟨378, 379, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_201 :
    sms2_00_evBoxOk 2 ⟨379, 380, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_202 :
    sms2_00_evBoxOk 2 ⟨380, 381, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_203 :
    sms2_00_evBoxOk 2 ⟨381, 382, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_204 :
    sms2_00_evBoxOk 2 ⟨382, 383, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_205 :
    sms2_00_evBoxOk 2 ⟨383, 384, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_206 :
    sms2_00_evBoxOk 2 ⟨192, 193, 32, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_207 :
    sms2_00_evBoxOk 2 ⟨193, 194, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_208 :
    sms2_00_evBoxOk 2 ⟨194, 195, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_209 :
    sms2_00_evBoxOk 2 ⟨195, 196, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_210 :
    sms2_00_evBoxOk 2 ⟨196, 197, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_211 :
    sms2_00_evBoxOk 2 ⟨197, 198, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_212 :
    sms2_00_evBoxOk 2 ⟨198, 199, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_213 :
    sms2_00_evBoxOk 2 ⟨199, 200, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_214 :
    sms2_00_evBoxOk 2 ⟨200, 201, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_215 :
    sms2_00_evBoxOk 2 ⟨201, 202, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_216 :
    sms2_00_evBoxOk 2 ⟨202, 203, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_217 :
    sms2_00_evBoxOk 2 ⟨203, 204, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_218 :
    sms2_00_evBoxOk 2 ⟨204, 205, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_219 :
    sms2_00_evBoxOk 2 ⟨205, 206, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_220 :
    sms2_00_evBoxOk 2 ⟨206, 207, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_221 :
    sms2_00_evBoxOk 2 ⟨207, 208, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_222 :
    sms2_00_evBoxOk 2 ⟨208, 209, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_223 :
    sms2_00_evBoxOk 2 ⟨209, 210, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_224 :
    sms2_00_evBoxOk 2 ⟨210, 211, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_225 :
    sms2_00_evBoxOk 2 ⟨211, 212, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_226 :
    sms2_00_evBoxOk 2 ⟨212, 213, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_227 :
    sms2_00_evBoxOk 2 ⟨213, 214, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_228 :
    sms2_00_evBoxOk 2 ⟨214, 215, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_229 :
    sms2_00_evBoxOk 2 ⟨215, 216, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_230 :
    sms2_00_evBoxOk 2 ⟨216, 217, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_231 :
    sms2_00_evBoxOk 2 ⟨217, 218, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_232 :
    sms2_00_evBoxOk 2 ⟨218, 219, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_233 :
    sms2_00_evBoxOk 2 ⟨219, 220, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_234 :
    sms2_00_evBoxOk 2 ⟨220, 221, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_235 :
    sms2_00_evBoxOk 2 ⟨221, 222, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_236 :
    sms2_00_evBoxOk 2 ⟨222, 223, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_237 :
    sms2_00_evBoxOk 2 ⟨223, 224, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_238 :
    sms2_00_evBoxOk 2 ⟨224, 225, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_239 :
    sms2_00_evBoxOk 2 ⟨225, 226, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_240 :
    sms2_00_evBoxOk 2 ⟨226, 227, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_241 :
    sms2_00_evBoxOk 2 ⟨227, 228, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_242 :
    sms2_00_evBoxOk 2 ⟨228, 229, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_243 :
    sms2_00_evBoxOk 2 ⟨229, 230, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_244 :
    sms2_00_evBoxOk 2 ⟨230, 231, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_245 :
    sms2_00_evBoxOk 2 ⟨231, 232, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_246 :
    sms2_00_evBoxOk 2 ⟨232, 233, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_247 :
    sms2_00_evBoxOk 2 ⟨233, 234, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_248 :
    sms2_00_evBoxOk 2 ⟨234, 235, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_249 :
    sms2_00_evBoxOk 2 ⟨235, 236, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_250 :
    sms2_00_evBoxOk 2 ⟨236, 237, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_251 :
    sms2_00_evBoxOk 2 ⟨237, 238, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_252 :
    sms2_00_evBoxOk 2 ⟨238, 239, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_253 :
    sms2_00_evBoxOk 2 ⟨239, 240, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_254 :
    sms2_00_evBoxOk 2 ⟨240, 241, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_255 :
    sms2_00_evBoxOk 2 ⟨241, 242, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_256 :
    sms2_00_evBoxOk 2 ⟨242, 243, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_257 :
    sms2_00_evBoxOk 2 ⟨243, 244, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_258 :
    sms2_00_evBoxOk 2 ⟨244, 245, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_259 :
    sms2_00_evBoxOk 2 ⟨245, 246, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_260 :
    sms2_00_evBoxOk 2 ⟨246, 247, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_261 :
    sms2_00_evBoxOk 2 ⟨247, 248, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_262 :
    sms2_00_evBoxOk 2 ⟨248, 249, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_263 :
    sms2_00_evBoxOk 2 ⟨249, 250, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_264 :
    sms2_00_evBoxOk 2 ⟨250, 251, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_265 :
    sms2_00_evBoxOk 2 ⟨251, 252, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_266 :
    sms2_00_evBoxOk 2 ⟨252, 253, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_267 :
    sms2_00_evBoxOk 2 ⟨253, 254, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_268 :
    sms2_00_evBoxOk 2 ⟨254, 255, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_269 :
    sms2_00_evBoxOk 2 ⟨255, 256, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_270 :
    sms2_00_evBoxOk 2 ⟨256, 257, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_271 :
    sms2_00_evBoxOk 2 ⟨257, 258, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_272 :
    sms2_00_evBoxOk 2 ⟨258, 259, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_273 :
    sms2_00_evBoxOk 2 ⟨259, 260, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_274 :
    sms2_00_evBoxOk 2 ⟨260, 261, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_275 :
    sms2_00_evBoxOk 2 ⟨261, 262, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_276 :
    sms2_00_evBoxOk 2 ⟨262, 263, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_277 :
    sms2_00_evBoxOk 2 ⟨263, 264, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_278 :
    sms2_00_evBoxOk 2 ⟨264, 265, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_279 :
    sms2_00_evBoxOk 2 ⟨265, 266, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_280 :
    sms2_00_evBoxOk 2 ⟨266, 267, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_281 :
    sms2_00_evBoxOk 2 ⟨267, 268, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_282 :
    sms2_00_evBoxOk 2 ⟨268, 269, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_283 :
    sms2_00_evBoxOk 2 ⟨269, 270, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_284 :
    sms2_00_evBoxOk 2 ⟨270, 271, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_285 :
    sms2_00_evBoxOk 2 ⟨271, 272, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_286 :
    sms2_00_evBoxOk 2 ⟨272, 273, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_287 :
    sms2_00_evBoxOk 2 ⟨273, 274, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_288 :
    sms2_00_evBoxOk 2 ⟨274, 275, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_289 :
    sms2_00_evBoxOk 2 ⟨275, 276, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_290 :
    sms2_00_evBoxOk 2 ⟨276, 277, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_291 :
    sms2_00_evBoxOk 2 ⟨277, 278, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_292 :
    sms2_00_evBoxOk 2 ⟨278, 279, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_293 :
    sms2_00_evBoxOk 2 ⟨279, 280, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_294 :
    sms2_00_evBoxOk 2 ⟨280, 281, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_295 :
    sms2_00_evBoxOk 2 ⟨281, 282, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_296 :
    sms2_00_evBoxOk 2 ⟨282, 283, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_297 :
    sms2_00_evBoxOk 2 ⟨283, 284, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_298 :
    sms2_00_evBoxOk 2 ⟨284, 285, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_299 :
    sms2_00_evBoxOk 2 ⟨285, 286, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_300 :
    sms2_00_evBoxOk 2 ⟨286, 287, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_301 :
    sms2_00_evBoxOk 2 ⟨287, 288, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_302 :
    sms2_00_evBoxOk 2 ⟨288, 289, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_303 :
    sms2_00_evBoxOk 2 ⟨289, 290, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_304 :
    sms2_00_evBoxOk 2 ⟨290, 291, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_305 :
    sms2_00_evBoxOk 2 ⟨291, 292, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_306 :
    sms2_00_evBoxOk 2 ⟨292, 293, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_307 :
    sms2_00_evBoxOk 2 ⟨293, 294, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_308 :
    sms2_00_evBoxOk 2 ⟨294, 295, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_309 :
    sms2_00_evBoxOk 2 ⟨295, 296, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_310 :
    sms2_00_evBoxOk 2 ⟨296, 297, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_311 :
    sms2_00_evBoxOk 2 ⟨297, 298, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_312 :
    sms2_00_evBoxOk 2 ⟨596, 597, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_313 :
    sms2_00_evBoxOk 2 ⟨597, 598, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_314 :
    sms2_00_evBoxOk 2 ⟨598, 599, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_315 :
    sms2_00_evBoxOk 2 ⟨599, 600, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_316 :
    sms2_00_evBoxOk 2 ⟨600, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_317 :
    sms2_00_evBoxOk 2 ⟨601, 602, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_318 :
    sms2_00_evBoxOk 2 ⟨602, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_319 :
    sms2_00_evBoxOk 2 ⟨603, 604, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_320 :
    sms2_00_evBoxOk 2 ⟨604, 605, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_321 :
    sms2_00_evBoxOk 2 ⟨605, 606, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_322 :
    sms2_00_evBoxOk 2 ⟨606, 607, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_323 :
    sms2_00_evBoxOk 2 ⟨607, 608, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_324 :
    sms2_00_evBoxOk 2 ⟨608, 609, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_325 :
    sms2_00_evBoxOk 2 ⟨609, 610, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_326 :
    sms2_00_evBoxOk 2 ⟨610, 611, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_327 :
    sms2_00_evBoxOk 2 ⟨611, 612, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_328 :
    sms2_00_evBoxOk 2 ⟨612, 613, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_329 :
    sms2_00_evBoxOk 2 ⟨613, 614, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_330 :
    sms2_00_evBoxOk 2 ⟨614, 615, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_331 :
    sms2_00_evBoxOk 2 ⟨615, 616, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_332 :
    sms2_00_evBoxOk 2 ⟨616, 617, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_333 :
    sms2_00_evBoxOk 2 ⟨617, 618, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_334 :
    sms2_00_evBoxOk 2 ⟨618, 619, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_335 :
    sms2_00_evBoxOk 2 ⟨619, 620, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_336 :
    sms2_00_evBoxOk 2 ⟨620, 621, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_337 :
    sms2_00_evBoxOk 2 ⟨621, 622, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_338 :
    sms2_00_evBoxOk 2 ⟨622, 623, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_339 :
    sms2_00_evBoxOk 2 ⟨623, 624, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_340 :
    sms2_00_evBoxOk 2 ⟨624, 625, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_341 :
    sms2_00_evBoxOk 2 ⟨625, 626, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_342 :
    sms2_00_evBoxOk 2 ⟨626, 627, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_343 :
    sms2_00_evBoxOk 2 ⟨627, 628, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_344 :
    sms2_00_evBoxOk 2 ⟨628, 629, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_345 :
    sms2_00_evBoxOk 2 ⟨629, 630, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_346 :
    sms2_00_evBoxOk 2 ⟨630, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_347 :
    sms2_00_evBoxOk 2 ⟨631, 632, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_348 :
    sms2_00_evBoxOk 2 ⟨632, 633, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_349 :
    sms2_00_evBoxOk 2 ⟨633, 634, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_350 :
    sms2_00_evBoxOk 2 ⟨634, 635, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_351 :
    sms2_00_evBoxOk 2 ⟨635, 636, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_352 :
    sms2_00_evBoxOk 2 ⟨636, 637, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_353 :
    sms2_00_evBoxOk 2 ⟨637, 639, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_354 :
    sms2_00_evBoxOk 2 ⟨639, 641, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_355 :
    sms2_00_evBoxOk 2 ⟨641, 643, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_356 :
    sms2_00_evBoxOk 2 ⟨643, 645, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_357 :
    sms2_00_evBoxOk 2 ⟨645, 647, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_358 :
    sms2_00_evBoxOk 2 ⟨647, 649, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_359 :
    sms2_00_evBoxOk 2 ⟨649, 651, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_360 :
    sms2_00_evBoxOk 2 ⟨651, 653, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_361 :
    sms2_00_evBoxOk 2 ⟨653, 655, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_362 :
    sms2_00_evBoxOk 2 ⟨655, 657, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_363 :
    sms2_00_evBoxOk 2 ⟨657, 659, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_364 :
    sms2_00_evBoxOk 2 ⟨659, 661, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_365 :
    sms2_00_evBoxOk 2 ⟨661, 663, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_366 :
    sms2_00_evBoxOk 2 ⟨663, 665, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_367 :
    sms2_00_evBoxOk 2 ⟨665, 667, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_368 :
    sms2_00_evBoxOk 2 ⟨667, 669, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_369 :
    sms2_00_evBoxOk 2 ⟨669, 671, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_370 :
    sms2_00_evBoxOk 2 ⟨671, 675, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_371 :
    sms2_00_evBoxOk 2 ⟨675, 679, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_372 :
    sms2_00_evBoxOk 2 ⟨679, 683, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_373 :
    sms2_00_evBoxOk 2 ⟨683, 687, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_374 :
    sms2_00_evBoxOk 2 ⟨687, 691, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_375 :
    sms2_00_evBoxOk 2 ⟨691, 695, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_376 :
    sms2_00_evBoxOk 2 ⟨695, 699, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_377 :
    sms2_00_evBoxOk 2 ⟨699, 703, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_378 :
    sms2_00_evBoxOk 2 ⟨703, 707, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_379 :
    sms2_00_evBoxOk 2 ⟨707, 711, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_380 :
    sms2_00_evBoxOk 2 ⟨711, 715, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_381 :
    sms2_00_evBoxOk 2 ⟨715, 719, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_382 :
    sms2_00_evBoxOk 2 ⟨719, 723, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_383 :
    sms2_00_evBoxOk 2 ⟨723, 727, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_384 :
    sms2_00_evBoxOk 2 ⟨727, 731, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_385 :
    sms2_00_evBoxOk 2 ⟨731, 735, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_386 :
    sms2_00_evBoxOk 2 ⟨735, 739, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_387 :
    sms2_00_evBoxOk 2 ⟨739, 743, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_388 :
    sms2_00_evBoxOk 2 ⟨743, 747, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_389 :
    sms2_00_evBoxOk 2 ⟨747, 755, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_390 :
    sms2_00_evBoxOk 2 ⟨755, 763, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_391 :
    sms2_00_evBoxOk 2 ⟨763, 771, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_392 :
    sms2_00_evBoxOk 2 ⟨771, 779, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_393 :
    sms2_00_evBoxOk 2 ⟨779, 787, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_394 :
    sms2_00_evBoxOk 2 ⟨787, 795, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_395 :
    sms2_00_evBoxOk 2 ⟨795, 803, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_396 :
    sms2_00_evBoxOk 2 ⟨803, 811, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_397 :
    sms2_00_evBoxOk 2 ⟨811, 819, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_398 :
    sms2_00_evBoxOk 2 ⟨819, 827, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_399 :
    sms2_00_evBoxOk 2 ⟨827, 835, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_400 :
    sms2_00_evBoxOk 2 ⟨835, 843, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_401 :
    sms2_00_evBoxOk 2 ⟨843, 851, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_402 :
    sms2_00_evBoxOk 2 ⟨851, 859, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_403 :
    sms2_00_evBoxOk 2 ⟨859, 867, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_404 :
    sms2_00_evBoxOk 2 ⟨867, 875, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_405 :
    sms2_00_evBoxOk 2 ⟨875, 883, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_406 :
    sms2_00_evBoxOk 2 ⟨883, 891, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_407 :
    sms2_00_evBoxOk 2 ⟨891, 899, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_408 :
    sms2_00_evBoxOk 2 ⟨899, 907, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_409 :
    sms2_00_evBoxOk 2 ⟨907, 923, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_410 :
    sms2_00_evBoxOk 2 ⟨923, 939, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_411 :
    sms2_00_evBoxOk 2 ⟨939, 955, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_412 :
    sms2_00_evBoxOk 2 ⟨955, 971, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_413 :
    sms2_00_evBoxOk 2 ⟨971, 987, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_414 :
    sms2_00_evBoxOk 2 ⟨987, 1003, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_415 :
    sms2_00_evBoxOk 2 ⟨1003, 1019, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_416 :
    sms2_00_evBoxOk 2 ⟨1019, 1035, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_417 :
    sms2_00_evBoxOk 2 ⟨1035, 1051, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_418 :
    sms2_00_evBoxOk 2 ⟨1051, 1067, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_419 :
    sms2_00_evBoxOk 2 ⟨1067, 1083, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_420 :
    sms2_00_evBoxOk 2 ⟨1083, 1099, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_421 :
    sms2_00_evBoxOk 2 ⟨1099, 1115, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_422 :
    sms2_00_evBoxOk 2 ⟨1115, 1131, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_423 :
    sms2_00_evBoxOk 2 ⟨1131, 1147, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_424 :
    sms2_00_evBoxOk 2 ⟨1147, 1163, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_425 :
    sms2_00_evBoxOk 2 ⟨1163, 1179, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_426 :
    sms2_00_evBoxOk 2 ⟨1179, 1195, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_427 :
    sms2_00_evBoxOk 2 ⟨1195, 1211, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_428 :
    sms2_00_evBoxOk 2 ⟨1211, 1227, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_429 :
    sms2_00_evBoxOk 2 ⟨1227, 1259, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_430 :
    sms2_00_evBoxOk 2 ⟨1259, 1291, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_431 :
    sms2_00_evBoxOk 2 ⟨1291, 1323, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_432 :
    sms2_00_evBoxOk 2 ⟨1323, 1355, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_433 :
    sms2_00_evBoxOk 2 ⟨1355, 1387, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_434 :
    sms2_00_evBoxOk 2 ⟨1387, 1419, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_435 :
    sms2_00_evBoxOk 2 ⟨1419, 1451, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_436 :
    sms2_00_evBoxOk 2 ⟨1451, 1483, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_437 :
    sms2_00_evBoxOk 2 ⟨1483, 1515, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_438 :
    sms2_00_evBoxOk 2 ⟨1515, 1547, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_439 :
    sms2_00_evBoxOk 2 ⟨1547, 1579, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_440 :
    sms2_00_evBoxOk 2 ⟨1579, 1611, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_441 :
    sms2_00_evBoxOk 2 ⟨1611, 1643, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_442 :
    sms2_00_evBoxOk 2 ⟨1643, 1675, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_443 :
    sms2_00_evBoxOk 2 ⟨1675, 1707, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_444 :
    sms2_00_evBoxOk 2 ⟨1707, 1739, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_445 :
    sms2_00_evBoxOk 2 ⟨1739, 1771, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_446 :
    sms2_00_evBoxOk 2 ⟨1771, 1803, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_447 :
    sms2_00_evBoxOk 2 ⟨1803, 1835, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_448 :
    sms2_00_evBoxOk 2 ⟨1835, 1867, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_449 :
    sms2_00_evBoxOk 2 ⟨1867, 1899, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_450 :
    sms2_00_evBoxOk 2 ⟨1899, 1963, 64, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_451 :
    sms2_00_evBoxOk 2 ⟨1963, 2027, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_452 :
    sms2_00_evBoxOk 2 ⟨2027, 2091, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_453 :
    sms2_00_evBoxOk 2 ⟨2091, 2155, 64, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_454 :
    sms2_00_evBoxOk 2 ⟨2155, 2219, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_455 :
    sms2_00_evBoxOk 2 ⟨2219, 2283, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_456 :
    sms2_00_evBoxOk 2 ⟨2283, 2347, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_457 :
    sms2_00_evBoxOk 2 ⟨2347, 2411, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_458 :
    sms2_00_evBoxOk 2 ⟨2411, 2475, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_459 :
    sms2_00_evBoxOk 2 ⟨2475, 2539, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_460 :
    sms2_00_evBoxOk 2 ⟨2539, 2603, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_461 :
    sms2_00_evBoxOk 2 ⟨2603, 2667, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_462 :
    sms2_00_evBoxOk 2 ⟨2667, 2731, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_463 :
    sms2_00_evBoxOk 2 ⟨2731, 2795, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_464 :
    sms2_00_evBoxOk 2 ⟨2795, 2859, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_465 :
    sms2_00_evBoxOk 2 ⟨2859, 2923, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_466 :
    sms2_00_evBoxOk 2 ⟨2923, 2987, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_467 :
    sms2_00_evBoxOk 2 ⟨2987, 3072, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev2_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      2 48 1
      503 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      2 48 1
      3 1 (sms2_00_ev2_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_59 <|
  hr
private theorem sms2_00_ev2_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      2 48 1
      637 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      2 48 1
      503 128 (sms2_00_ev2_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_119 <|
  hr
private theorem sms2_00_ev2_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      2 48 1
      722 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      2 48 1
      637 128 (sms2_00_ev2_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_179 <|
  hr
private theorem sms2_00_ev2_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      2 48 1
      226 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      2 48 1
      722 128 (sms2_00_ev2_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_239 <|
  hr
private theorem sms2_00_ev2_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      2 48 1
      286 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      2 48 1
      226 32 (sms2_00_ev2_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_299 <|
  hr
private theorem sms2_00_ev2_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      2 48 1
      651 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      2 48 1
      286 32 (sms2_00_ev2_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_359 <|
  hr
private theorem sms2_00_ev2_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      2 48 1
      1083 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      2 48 1
      651 64 (sms2_00_ev2_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_419 <|
  hr
private theorem sms2_00_ev2_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      2 48 1
      1083 64 sms2_00_ev2_boxes_c7 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_465 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_466 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev2_467 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem sms2_00_ev2_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      2 48 1
      3 1 sms2_00_ev2_boxes = true :=
  sms2_00_ev2_ok_s0 <|
  sms2_00_ev2_ok_s1 <|
  sms2_00_ev2_ok_s2 <|
  sms2_00_ev2_ok_s3 <|
  sms2_00_ev2_ok_s4 <|
  sms2_00_ev2_ok_s5 <|
  sms2_00_ev2_ok_s6 <|
  sms2_00_ev2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
