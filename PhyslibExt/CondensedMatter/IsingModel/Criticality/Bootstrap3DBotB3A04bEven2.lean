/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A04bCore

/-!
# Mixed Even Chunk 2 for `[0.517,0.5184]x[1.227,1.23]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b3a_04b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_04b_ev4_0 :
    b3a_04b_evBoxOk 4 ⟨320, 321, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_1 :
    b3a_04b_evBoxOk 4 ⟨321, 323, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_2 :
    b3a_04b_evBoxOk 4 ⟨323, 325, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_3 :
    b3a_04b_evBoxOk 4 ⟨325, 327, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_4 :
    b3a_04b_evBoxOk 4 ⟨327, 329, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_5 :
    b3a_04b_evBoxOk 4 ⟨329, 331, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_6 :
    b3a_04b_evBoxOk 4 ⟨331, 333, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_7 :
    b3a_04b_evBoxOk 4 ⟨333, 335, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_8 :
    b3a_04b_evBoxOk 4 ⟨335, 337, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_9 :
    b3a_04b_evBoxOk 4 ⟨337, 339, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_10 :
    b3a_04b_evBoxOk 4 ⟨339, 341, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_11 :
    b3a_04b_evBoxOk 4 ⟨341, 343, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_12 :
    b3a_04b_evBoxOk 4 ⟨343, 345, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_13 :
    b3a_04b_evBoxOk 4 ⟨345, 347, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_14 :
    b3a_04b_evBoxOk 4 ⟨347, 349, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_15 :
    b3a_04b_evBoxOk 4 ⟨349, 351, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_16 :
    b3a_04b_evBoxOk 4 ⟨351, 353, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_17 :
    b3a_04b_evBoxOk 4 ⟨353, 355, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_18 :
    b3a_04b_evBoxOk 4 ⟨355, 357, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_19 :
    b3a_04b_evBoxOk 4 ⟨357, 359, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_20 :
    b3a_04b_evBoxOk 4 ⟨359, 361, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_21 :
    b3a_04b_evBoxOk 4 ⟨361, 363, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_22 :
    b3a_04b_evBoxOk 4 ⟨363, 365, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_23 :
    b3a_04b_evBoxOk 4 ⟨365, 367, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_24 :
    b3a_04b_evBoxOk 4 ⟨367, 369, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_25 :
    b3a_04b_evBoxOk 4 ⟨369, 371, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_26 :
    b3a_04b_evBoxOk 4 ⟨371, 373, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_27 :
    b3a_04b_evBoxOk 4 ⟨373, 375, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_28 :
    b3a_04b_evBoxOk 4 ⟨375, 377, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_29 :
    b3a_04b_evBoxOk 4 ⟨377, 379, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_30 :
    b3a_04b_evBoxOk 4 ⟨379, 381, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_31 :
    b3a_04b_evBoxOk 4 ⟨381, 383, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_32 :
    b3a_04b_evBoxOk 4 ⟨383, 385, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_33 :
    b3a_04b_evBoxOk 4 ⟨385, 387, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_34 :
    b3a_04b_evBoxOk 4 ⟨387, 389, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_35 :
    b3a_04b_evBoxOk 4 ⟨389, 391, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_36 :
    b3a_04b_evBoxOk 4 ⟨391, 393, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_37 :
    b3a_04b_evBoxOk 4 ⟨393, 395, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_38 :
    b3a_04b_evBoxOk 4 ⟨395, 397, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_39 :
    b3a_04b_evBoxOk 4 ⟨397, 399, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_40 :
    b3a_04b_evBoxOk 4 ⟨399, 401, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_41 :
    b3a_04b_evBoxOk 4 ⟨401, 403, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_42 :
    b3a_04b_evBoxOk 4 ⟨403, 405, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_43 :
    b3a_04b_evBoxOk 4 ⟨405, 407, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_44 :
    b3a_04b_evBoxOk 4 ⟨407, 409, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_45 :
    b3a_04b_evBoxOk 4 ⟨409, 411, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_46 :
    b3a_04b_evBoxOk 4 ⟨411, 413, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_47 :
    b3a_04b_evBoxOk 4 ⟨413, 415, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_48 :
    b3a_04b_evBoxOk 4 ⟨415, 417, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_49 :
    b3a_04b_evBoxOk 4 ⟨417, 419, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_50 :
    b3a_04b_evBoxOk 4 ⟨419, 421, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_51 :
    b3a_04b_evBoxOk 4 ⟨421, 423, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_52 :
    b3a_04b_evBoxOk 4 ⟨423, 425, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_53 :
    b3a_04b_evBoxOk 4 ⟨425, 427, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_54 :
    b3a_04b_evBoxOk 4 ⟨427, 429, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_55 :
    b3a_04b_evBoxOk 4 ⟨429, 431, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_56 :
    b3a_04b_evBoxOk 4 ⟨431, 433, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_57 :
    b3a_04b_evBoxOk 4 ⟨433, 435, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_58 :
    b3a_04b_evBoxOk 4 ⟨435, 437, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_59 :
    b3a_04b_evBoxOk 4 ⟨437, 439, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_60 :
    b3a_04b_evBoxOk 4 ⟨439, 441, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_61 :
    b3a_04b_evBoxOk 4 ⟨441, 443, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_62 :
    b3a_04b_evBoxOk 4 ⟨443, 445, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_63 :
    b3a_04b_evBoxOk 4 ⟨445, 447, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_64 :
    b3a_04b_evBoxOk 4 ⟨447, 449, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_65 :
    b3a_04b_evBoxOk 4 ⟨449, 451, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_66 :
    b3a_04b_evBoxOk 4 ⟨451, 453, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_67 :
    b3a_04b_evBoxOk 4 ⟨453, 455, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_68 :
    b3a_04b_evBoxOk 4 ⟨455, 457, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_69 :
    b3a_04b_evBoxOk 4 ⟨457, 459, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_70 :
    b3a_04b_evBoxOk 4 ⟨459, 461, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_71 :
    b3a_04b_evBoxOk 4 ⟨461, 463, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_72 :
    b3a_04b_evBoxOk 4 ⟨463, 465, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_73 :
    b3a_04b_evBoxOk 4 ⟨465, 467, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_74 :
    b3a_04b_evBoxOk 4 ⟨467, 469, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_75 :
    b3a_04b_evBoxOk 4 ⟨469, 471, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_76 :
    b3a_04b_evBoxOk 4 ⟨471, 473, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_77 :
    b3a_04b_evBoxOk 4 ⟨473, 475, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_78 :
    b3a_04b_evBoxOk 4 ⟨475, 477, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_79 :
    b3a_04b_evBoxOk 4 ⟨477, 479, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_80 :
    b3a_04b_evBoxOk 4 ⟨479, 481, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_81 :
    b3a_04b_evBoxOk 4 ⟨481, 483, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_82 :
    b3a_04b_evBoxOk 4 ⟨483, 485, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_83 :
    b3a_04b_evBoxOk 4 ⟨485, 487, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_84 :
    b3a_04b_evBoxOk 4 ⟨487, 489, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_85 :
    b3a_04b_evBoxOk 4 ⟨489, 491, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_86 :
    b3a_04b_evBoxOk 4 ⟨491, 493, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_87 :
    b3a_04b_evBoxOk 4 ⟨493, 495, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_88 :
    b3a_04b_evBoxOk 4 ⟨495, 497, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_89 :
    b3a_04b_evBoxOk 4 ⟨497, 499, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_90 :
    b3a_04b_evBoxOk 4 ⟨499, 501, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_91 :
    b3a_04b_evBoxOk 4 ⟨501, 503, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_92 :
    b3a_04b_evBoxOk 4 ⟨503, 505, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_93 :
    b3a_04b_evBoxOk 4 ⟨505, 507, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_94 :
    b3a_04b_evBoxOk 4 ⟨507, 509, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_95 :
    b3a_04b_evBoxOk 4 ⟨509, 511, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_96 :
    b3a_04b_evBoxOk 4 ⟨511, 513, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_97 :
    b3a_04b_evBoxOk 4 ⟨513, 515, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_98 :
    b3a_04b_evBoxOk 4 ⟨515, 517, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_99 :
    b3a_04b_evBoxOk 4 ⟨517, 519, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_100 :
    b3a_04b_evBoxOk 4 ⟨519, 521, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_101 :
    b3a_04b_evBoxOk 4 ⟨521, 523, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_102 :
    b3a_04b_evBoxOk 4 ⟨523, 525, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_103 :
    b3a_04b_evBoxOk 4 ⟨525, 527, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_104 :
    b3a_04b_evBoxOk 4 ⟨527, 529, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_105 :
    b3a_04b_evBoxOk 4 ⟨529, 531, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_106 :
    b3a_04b_evBoxOk 4 ⟨531, 533, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_107 :
    b3a_04b_evBoxOk 4 ⟨533, 535, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_108 :
    b3a_04b_evBoxOk 4 ⟨535, 537, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_109 :
    b3a_04b_evBoxOk 4 ⟨537, 539, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_110 :
    b3a_04b_evBoxOk 4 ⟨539, 541, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_111 :
    b3a_04b_evBoxOk 4 ⟨541, 543, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_112 :
    b3a_04b_evBoxOk 4 ⟨543, 545, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_113 :
    b3a_04b_evBoxOk 4 ⟨545, 547, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_114 :
    b3a_04b_evBoxOk 4 ⟨547, 549, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_115 :
    b3a_04b_evBoxOk 4 ⟨549, 551, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_116 :
    b3a_04b_evBoxOk 4 ⟨551, 553, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_117 :
    b3a_04b_evBoxOk 4 ⟨553, 555, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_118 :
    b3a_04b_evBoxOk 4 ⟨555, 557, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_119 :
    b3a_04b_evBoxOk 4 ⟨557, 559, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_120 :
    b3a_04b_evBoxOk 4 ⟨559, 561, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_121 :
    b3a_04b_evBoxOk 4 ⟨561, 563, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_122 :
    b3a_04b_evBoxOk 4 ⟨563, 565, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_123 :
    b3a_04b_evBoxOk 4 ⟨565, 567, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_124 :
    b3a_04b_evBoxOk 4 ⟨567, 569, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_125 :
    b3a_04b_evBoxOk 4 ⟨569, 571, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_126 :
    b3a_04b_evBoxOk 4 ⟨571, 573, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_127 :
    b3a_04b_evBoxOk 4 ⟨573, 575, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_128 :
    b3a_04b_evBoxOk 4 ⟨575, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_129 :
    b3a_04b_evBoxOk 4 ⟨577, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_130 :
    b3a_04b_evBoxOk 4 ⟨579, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_131 :
    b3a_04b_evBoxOk 4 ⟨581, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_132 :
    b3a_04b_evBoxOk 4 ⟨583, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_133 :
    b3a_04b_evBoxOk 4 ⟨585, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_134 :
    b3a_04b_evBoxOk 4 ⟨587, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_135 :
    b3a_04b_evBoxOk 4 ⟨589, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_136 :
    b3a_04b_evBoxOk 4 ⟨591, 593, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_137 :
    b3a_04b_evBoxOk 4 ⟨593, 595, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_138 :
    b3a_04b_evBoxOk 4 ⟨595, 597, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_139 :
    b3a_04b_evBoxOk 4 ⟨597, 599, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_140 :
    b3a_04b_evBoxOk 4 ⟨599, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_141 :
    b3a_04b_evBoxOk 4 ⟨601, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_142 :
    b3a_04b_evBoxOk 4 ⟨603, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_143 :
    b3a_04b_evBoxOk 4 ⟨605, 607, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_144 :
    b3a_04b_evBoxOk 4 ⟨607, 609, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_145 :
    b3a_04b_evBoxOk 4 ⟨609, 611, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_146 :
    b3a_04b_evBoxOk 4 ⟨611, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_147 :
    b3a_04b_evBoxOk 4 ⟨613, 615, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_148 :
    b3a_04b_evBoxOk 4 ⟨615, 619, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_149 :
    b3a_04b_evBoxOk 4 ⟨619, 623, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_150 :
    b3a_04b_evBoxOk 4 ⟨623, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_151 :
    b3a_04b_evBoxOk 4 ⟨627, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_152 :
    b3a_04b_evBoxOk 4 ⟨631, 635, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_153 :
    b3a_04b_evBoxOk 4 ⟨635, 639, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_154 :
    b3a_04b_evBoxOk 4 ⟨639, 643, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_155 :
    b3a_04b_evBoxOk 4 ⟨643, 647, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_156 :
    b3a_04b_evBoxOk 4 ⟨647, 651, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_157 :
    b3a_04b_evBoxOk 4 ⟨651, 655, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_158 :
    b3a_04b_evBoxOk 4 ⟨655, 659, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_159 :
    b3a_04b_evBoxOk 4 ⟨659, 663, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_160 :
    b3a_04b_evBoxOk 4 ⟨663, 667, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_161 :
    b3a_04b_evBoxOk 4 ⟨667, 671, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_162 :
    b3a_04b_evBoxOk 4 ⟨671, 675, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_163 :
    b3a_04b_evBoxOk 4 ⟨675, 679, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_164 :
    b3a_04b_evBoxOk 4 ⟨679, 683, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_165 :
    b3a_04b_evBoxOk 4 ⟨683, 691, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_166 :
    b3a_04b_evBoxOk 4 ⟨691, 699, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_167 :
    b3a_04b_evBoxOk 4 ⟨699, 707, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_168 :
    b3a_04b_evBoxOk 4 ⟨707, 715, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_169 :
    b3a_04b_evBoxOk 4 ⟨715, 723, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_170 :
    b3a_04b_evBoxOk 4 ⟨723, 731, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_171 :
    b3a_04b_evBoxOk 4 ⟨731, 739, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_172 :
    b3a_04b_evBoxOk 4 ⟨739, 747, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_173 :
    b3a_04b_evBoxOk 4 ⟨747, 755, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_174 :
    b3a_04b_evBoxOk 4 ⟨755, 763, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_175 :
    b3a_04b_evBoxOk 4 ⟨763, 771, 64, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_176 :
    b3a_04b_evBoxOk 4 ⟨771, 779, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_177 :
    b3a_04b_evBoxOk 4 ⟨779, 787, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_178 :
    b3a_04b_evBoxOk 4 ⟨787, 803, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_179 :
    b3a_04b_evBoxOk 4 ⟨803, 819, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_180 :
    b3a_04b_evBoxOk 4 ⟨819, 835, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_181 :
    b3a_04b_evBoxOk 4 ⟨835, 851, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_182 :
    b3a_04b_evBoxOk 4 ⟨851, 867, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_183 :
    b3a_04b_evBoxOk 4 ⟨867, 883, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_184 :
    b3a_04b_evBoxOk 4 ⟨883, 899, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_185 :
    b3a_04b_evBoxOk 4 ⟨899, 915, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_186 :
    b3a_04b_evBoxOk 4 ⟨915, 931, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_187 :
    b3a_04b_evBoxOk 4 ⟨931, 947, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_188 :
    b3a_04b_evBoxOk 4 ⟨947, 963, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_189 :
    b3a_04b_evBoxOk 4 ⟨963, 979, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_190 :
    b3a_04b_evBoxOk 4 ⟨979, 995, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_191 :
    b3a_04b_evBoxOk 4 ⟨995, 1027, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_192 :
    b3a_04b_evBoxOk 4 ⟨1027, 1059, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_193 :
    b3a_04b_evBoxOk 4 ⟨1059, 1091, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_194 :
    b3a_04b_evBoxOk 4 ⟨1091, 1123, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_195 :
    b3a_04b_evBoxOk 4 ⟨1123, 1155, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_196 :
    b3a_04b_evBoxOk 4 ⟨1155, 1187, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_197 :
    b3a_04b_evBoxOk 4 ⟨1187, 1219, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_198 :
    b3a_04b_evBoxOk 4 ⟨1219, 1251, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_199 :
    b3a_04b_evBoxOk 4 ⟨1251, 1283, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_200 :
    b3a_04b_evBoxOk 4 ⟨1283, 1315, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_201 :
    b3a_04b_evBoxOk 4 ⟨1315, 1347, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_202 :
    b3a_04b_evBoxOk 4 ⟨1347, 1379, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_203 :
    b3a_04b_evBoxOk 4 ⟨1379, 1411, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_204 :
    b3a_04b_evBoxOk 4 ⟨1411, 1443, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_205 :
    b3a_04b_evBoxOk 4 ⟨1443, 1507, 64, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_206 :
    b3a_04b_evBoxOk 4 ⟨1507, 1571, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_207 :
    b3a_04b_evBoxOk 4 ⟨1571, 1635, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_208 :
    b3a_04b_evBoxOk 4 ⟨1635, 1699, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_209 :
    b3a_04b_evBoxOk 4 ⟨1699, 1763, 64, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_210 :
    b3a_04b_evBoxOk 4 ⟨1763, 1827, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_211 :
    b3a_04b_evBoxOk 4 ⟨1827, 1891, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_212 :
    b3a_04b_evBoxOk 4 ⟨1891, 1955, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_213 :
    b3a_04b_evBoxOk 4 ⟨1955, 2019, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_214 :
    b3a_04b_evBoxOk 4 ⟨2019, 2083, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_215 :
    b3a_04b_evBoxOk 4 ⟨2083, 2147, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_216 :
    b3a_04b_evBoxOk 4 ⟨2147, 2211, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_217 :
    b3a_04b_evBoxOk 4 ⟨2211, 2275, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_218 :
    b3a_04b_evBoxOk 4 ⟨2275, 2339, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_219 :
    b3a_04b_evBoxOk 4 ⟨2339, 2403, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_220 :
    b3a_04b_evBoxOk 4 ⟨2403, 2467, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_221 :
    b3a_04b_evBoxOk 4 ⟨2467, 2595, 64, 5, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_222 :
    b3a_04b_evBoxOk 4 ⟨2595, 2723, 64, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_223 :
    b3a_04b_evBoxOk 4 ⟨2723, 2851, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_224 :
    b3a_04b_evBoxOk 4 ⟨5702, 5923, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_225 :
    b3a_04b_evBoxOk 4 ⟨5923, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3a_04b_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_04b_m11 b3a_04b_m12 b3a_04b_m22
      b3a_04b_m11Col b3a_04b_m12Col b3a_04b_m22Col
      b3a_04b_hsI b3a_04b_hσI b3a_04b_heI
      4 48 1
      439 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_04b_m11 b3a_04b_m12 b3a_04b_m22
      b3a_04b_m11Col b3a_04b_m12Col b3a_04b_m22Col
      b3a_04b_hsI b3a_04b_hσI b3a_04b_heI
      4 48 1
      5 1 (b3a_04b_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_59 <|
  hr
private theorem b3a_04b_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_04b_m11 b3a_04b_m12 b3a_04b_m22
      b3a_04b_m11Col b3a_04b_m12Col b3a_04b_m22Col
      b3a_04b_hsI b3a_04b_hσI b3a_04b_heI
      4 48 1
      559 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_04b_m11 b3a_04b_m12 b3a_04b_m22
      b3a_04b_m11Col b3a_04b_m12Col b3a_04b_m22Col
      b3a_04b_hsI b3a_04b_hσI b3a_04b_heI
      4 48 1
      439 64 (b3a_04b_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_119 <|
  hr
private theorem b3a_04b_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_04b_m11 b3a_04b_m12 b3a_04b_m22
      b3a_04b_m11Col b3a_04b_m12Col b3a_04b_m22Col
      b3a_04b_hsI b3a_04b_hσI b3a_04b_heI
      4 48 1
      819 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_04b_m11 b3a_04b_m12 b3a_04b_m22
      b3a_04b_m11Col b3a_04b_m12Col b3a_04b_m22Col
      b3a_04b_hsI b3a_04b_hσI b3a_04b_heI
      4 48 1
      559 64 (b3a_04b_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_179 <|
  hr
private theorem b3a_04b_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_04b_m11 b3a_04b_m12 b3a_04b_m22
      b3a_04b_m11Col b3a_04b_m12Col b3a_04b_m22Col
      b3a_04b_hsI b3a_04b_hσI b3a_04b_heI
      4 48 1
      819 64 b3a_04b_ev4_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_04b_ev4_225 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b3a_04b_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_04b_m11 b3a_04b_m12 b3a_04b_m22
      b3a_04b_m11Col b3a_04b_m12Col b3a_04b_m22Col
      b3a_04b_hsI b3a_04b_hσI b3a_04b_heI
      4 48 1
      5 1 b3a_04b_ev4_boxes = true :=
  b3a_04b_ev4_ok_s0 <|
  b3a_04b_ev4_ok_s1 <|
  b3a_04b_ev4_ok_s2 <|
  b3a_04b_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
