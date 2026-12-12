/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B33bCore

/-!
# Mixed Even Chunk 2 for `[0.5105,0.512]x[1.3175,1.32]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m5b_33b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_33b_ev4_0 :
    m5b_33b_evBoxOk 4 ⟨320, 321, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_1 :
    m5b_33b_evBoxOk 4 ⟨321, 323, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_2 :
    m5b_33b_evBoxOk 4 ⟨323, 325, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_3 :
    m5b_33b_evBoxOk 4 ⟨325, 327, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_4 :
    m5b_33b_evBoxOk 4 ⟨327, 329, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_5 :
    m5b_33b_evBoxOk 4 ⟨329, 331, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_6 :
    m5b_33b_evBoxOk 4 ⟨331, 333, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_7 :
    m5b_33b_evBoxOk 4 ⟨333, 334, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_8 :
    m5b_33b_evBoxOk 4 ⟨334, 335, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_9 :
    m5b_33b_evBoxOk 4 ⟨335, 336, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_10 :
    m5b_33b_evBoxOk 4 ⟨336, 337, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_11 :
    m5b_33b_evBoxOk 4 ⟨337, 338, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_12 :
    m5b_33b_evBoxOk 4 ⟨338, 339, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_13 :
    m5b_33b_evBoxOk 4 ⟨339, 340, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_14 :
    m5b_33b_evBoxOk 4 ⟨340, 341, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_15 :
    m5b_33b_evBoxOk 4 ⟨341, 342, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_16 :
    m5b_33b_evBoxOk 4 ⟨342, 343, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_17 :
    m5b_33b_evBoxOk 4 ⟨343, 344, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_18 :
    m5b_33b_evBoxOk 4 ⟨344, 345, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_19 :
    m5b_33b_evBoxOk 4 ⟨345, 346, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_20 :
    m5b_33b_evBoxOk 4 ⟨346, 347, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_21 :
    m5b_33b_evBoxOk 4 ⟨347, 348, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_22 :
    m5b_33b_evBoxOk 4 ⟨348, 349, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_23 :
    m5b_33b_evBoxOk 4 ⟨349, 350, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_24 :
    m5b_33b_evBoxOk 4 ⟨350, 351, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_25 :
    m5b_33b_evBoxOk 4 ⟨351, 352, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_26 :
    m5b_33b_evBoxOk 4 ⟨352, 353, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_27 :
    m5b_33b_evBoxOk 4 ⟨353, 354, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_28 :
    m5b_33b_evBoxOk 4 ⟨354, 355, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_29 :
    m5b_33b_evBoxOk 4 ⟨355, 357, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_30 :
    m5b_33b_evBoxOk 4 ⟨357, 359, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_31 :
    m5b_33b_evBoxOk 4 ⟨359, 361, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_32 :
    m5b_33b_evBoxOk 4 ⟨361, 363, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_33 :
    m5b_33b_evBoxOk 4 ⟨363, 365, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_34 :
    m5b_33b_evBoxOk 4 ⟨365, 367, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_35 :
    m5b_33b_evBoxOk 4 ⟨367, 369, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_36 :
    m5b_33b_evBoxOk 4 ⟨369, 371, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_37 :
    m5b_33b_evBoxOk 4 ⟨371, 373, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_38 :
    m5b_33b_evBoxOk 4 ⟨373, 375, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_39 :
    m5b_33b_evBoxOk 4 ⟨375, 377, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_40 :
    m5b_33b_evBoxOk 4 ⟨377, 379, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_41 :
    m5b_33b_evBoxOk 4 ⟨379, 381, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_42 :
    m5b_33b_evBoxOk 4 ⟨381, 383, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_43 :
    m5b_33b_evBoxOk 4 ⟨383, 385, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_44 :
    m5b_33b_evBoxOk 4 ⟨385, 387, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_45 :
    m5b_33b_evBoxOk 4 ⟨387, 389, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_46 :
    m5b_33b_evBoxOk 4 ⟨389, 391, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_47 :
    m5b_33b_evBoxOk 4 ⟨391, 393, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_48 :
    m5b_33b_evBoxOk 4 ⟨393, 395, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_49 :
    m5b_33b_evBoxOk 4 ⟨395, 397, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_50 :
    m5b_33b_evBoxOk 4 ⟨397, 399, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_51 :
    m5b_33b_evBoxOk 4 ⟨399, 401, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_52 :
    m5b_33b_evBoxOk 4 ⟨401, 403, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_53 :
    m5b_33b_evBoxOk 4 ⟨403, 405, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_54 :
    m5b_33b_evBoxOk 4 ⟨405, 407, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_55 :
    m5b_33b_evBoxOk 4 ⟨407, 409, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_56 :
    m5b_33b_evBoxOk 4 ⟨409, 411, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_57 :
    m5b_33b_evBoxOk 4 ⟨411, 413, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_58 :
    m5b_33b_evBoxOk 4 ⟨413, 415, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_59 :
    m5b_33b_evBoxOk 4 ⟨415, 417, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_60 :
    m5b_33b_evBoxOk 4 ⟨417, 419, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_61 :
    m5b_33b_evBoxOk 4 ⟨419, 421, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_62 :
    m5b_33b_evBoxOk 4 ⟨421, 423, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_63 :
    m5b_33b_evBoxOk 4 ⟨423, 425, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_64 :
    m5b_33b_evBoxOk 4 ⟨425, 427, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_65 :
    m5b_33b_evBoxOk 4 ⟨427, 429, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_66 :
    m5b_33b_evBoxOk 4 ⟨429, 431, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_67 :
    m5b_33b_evBoxOk 4 ⟨431, 433, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_68 :
    m5b_33b_evBoxOk 4 ⟨433, 435, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_69 :
    m5b_33b_evBoxOk 4 ⟨435, 437, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_70 :
    m5b_33b_evBoxOk 4 ⟨437, 439, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_71 :
    m5b_33b_evBoxOk 4 ⟨439, 441, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_72 :
    m5b_33b_evBoxOk 4 ⟨441, 443, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_73 :
    m5b_33b_evBoxOk 4 ⟨443, 444, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_74 :
    m5b_33b_evBoxOk 4 ⟨444, 445, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_75 :
    m5b_33b_evBoxOk 4 ⟨445, 446, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_76 :
    m5b_33b_evBoxOk 4 ⟨446, 447, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_77 :
    m5b_33b_evBoxOk 4 ⟨447, 448, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_78 :
    m5b_33b_evBoxOk 4 ⟨448, 449, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_79 :
    m5b_33b_evBoxOk 4 ⟨449, 450, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_80 :
    m5b_33b_evBoxOk 4 ⟨450, 451, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_81 :
    m5b_33b_evBoxOk 4 ⟨451, 452, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_82 :
    m5b_33b_evBoxOk 4 ⟨452, 453, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_83 :
    m5b_33b_evBoxOk 4 ⟨453, 454, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_84 :
    m5b_33b_evBoxOk 4 ⟨454, 455, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_85 :
    m5b_33b_evBoxOk 4 ⟨455, 456, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_86 :
    m5b_33b_evBoxOk 4 ⟨456, 457, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_87 :
    m5b_33b_evBoxOk 4 ⟨457, 458, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_88 :
    m5b_33b_evBoxOk 4 ⟨458, 459, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_89 :
    m5b_33b_evBoxOk 4 ⟨459, 460, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_90 :
    m5b_33b_evBoxOk 4 ⟨460, 461, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_91 :
    m5b_33b_evBoxOk 4 ⟨461, 462, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_92 :
    m5b_33b_evBoxOk 4 ⟨462, 463, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_93 :
    m5b_33b_evBoxOk 4 ⟨463, 464, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_94 :
    m5b_33b_evBoxOk 4 ⟨464, 465, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_95 :
    m5b_33b_evBoxOk 4 ⟨465, 466, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_96 :
    m5b_33b_evBoxOk 4 ⟨466, 467, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_97 :
    m5b_33b_evBoxOk 4 ⟨467, 468, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_98 :
    m5b_33b_evBoxOk 4 ⟨468, 469, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_99 :
    m5b_33b_evBoxOk 4 ⟨469, 470, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_100 :
    m5b_33b_evBoxOk 4 ⟨470, 471, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_101 :
    m5b_33b_evBoxOk 4 ⟨471, 472, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_102 :
    m5b_33b_evBoxOk 4 ⟨472, 473, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_103 :
    m5b_33b_evBoxOk 4 ⟨473, 474, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_104 :
    m5b_33b_evBoxOk 4 ⟨474, 475, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_105 :
    m5b_33b_evBoxOk 4 ⟨475, 476, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_106 :
    m5b_33b_evBoxOk 4 ⟨476, 477, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_107 :
    m5b_33b_evBoxOk 4 ⟨477, 478, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_108 :
    m5b_33b_evBoxOk 4 ⟨478, 479, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_109 :
    m5b_33b_evBoxOk 4 ⟨479, 480, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_110 :
    m5b_33b_evBoxOk 4 ⟨480, 481, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_111 :
    m5b_33b_evBoxOk 4 ⟨481, 482, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_112 :
    m5b_33b_evBoxOk 4 ⟨241, 242, 32, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_113 :
    m5b_33b_evBoxOk 4 ⟨242, 243, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_114 :
    m5b_33b_evBoxOk 4 ⟨243, 244, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_115 :
    m5b_33b_evBoxOk 4 ⟨244, 245, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_116 :
    m5b_33b_evBoxOk 4 ⟨245, 246, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_117 :
    m5b_33b_evBoxOk 4 ⟨246, 247, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_118 :
    m5b_33b_evBoxOk 4 ⟨247, 248, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_119 :
    m5b_33b_evBoxOk 4 ⟨248, 249, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_120 :
    m5b_33b_evBoxOk 4 ⟨249, 250, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_121 :
    m5b_33b_evBoxOk 4 ⟨250, 251, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_122 :
    m5b_33b_evBoxOk 4 ⟨251, 252, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_123 :
    m5b_33b_evBoxOk 4 ⟨252, 253, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_124 :
    m5b_33b_evBoxOk 4 ⟨253, 254, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_125 :
    m5b_33b_evBoxOk 4 ⟨254, 255, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_126 :
    m5b_33b_evBoxOk 4 ⟨255, 256, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_127 :
    m5b_33b_evBoxOk 4 ⟨256, 257, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_128 :
    m5b_33b_evBoxOk 4 ⟨257, 258, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_129 :
    m5b_33b_evBoxOk 4 ⟨258, 259, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_130 :
    m5b_33b_evBoxOk 4 ⟨259, 260, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_131 :
    m5b_33b_evBoxOk 4 ⟨260, 261, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_132 :
    m5b_33b_evBoxOk 4 ⟨261, 262, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_133 :
    m5b_33b_evBoxOk 4 ⟨262, 263, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_134 :
    m5b_33b_evBoxOk 4 ⟨263, 264, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_135 :
    m5b_33b_evBoxOk 4 ⟨264, 265, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_136 :
    m5b_33b_evBoxOk 4 ⟨265, 266, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_137 :
    m5b_33b_evBoxOk 4 ⟨266, 267, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_138 :
    m5b_33b_evBoxOk 4 ⟨267, 268, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_139 :
    m5b_33b_evBoxOk 4 ⟨268, 269, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_140 :
    m5b_33b_evBoxOk 4 ⟨269, 270, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_141 :
    m5b_33b_evBoxOk 4 ⟨270, 271, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_142 :
    m5b_33b_evBoxOk 4 ⟨271, 272, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_143 :
    m5b_33b_evBoxOk 4 ⟨272, 273, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_144 :
    m5b_33b_evBoxOk 4 ⟨273, 274, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_145 :
    m5b_33b_evBoxOk 4 ⟨274, 275, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_146 :
    m5b_33b_evBoxOk 4 ⟨275, 276, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_147 :
    m5b_33b_evBoxOk 4 ⟨276, 277, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_148 :
    m5b_33b_evBoxOk 4 ⟨277, 278, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_149 :
    m5b_33b_evBoxOk 4 ⟨278, 279, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_150 :
    m5b_33b_evBoxOk 4 ⟨279, 280, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_151 :
    m5b_33b_evBoxOk 4 ⟨280, 281, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_152 :
    m5b_33b_evBoxOk 4 ⟨281, 282, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_153 :
    m5b_33b_evBoxOk 4 ⟨282, 283, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_154 :
    m5b_33b_evBoxOk 4 ⟨283, 284, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_155 :
    m5b_33b_evBoxOk 4 ⟨284, 285, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_156 :
    m5b_33b_evBoxOk 4 ⟨285, 286, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_157 :
    m5b_33b_evBoxOk 4 ⟨286, 287, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_158 :
    m5b_33b_evBoxOk 4 ⟨287, 288, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_159 :
    m5b_33b_evBoxOk 4 ⟨288, 289, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_160 :
    m5b_33b_evBoxOk 4 ⟨289, 290, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_161 :
    m5b_33b_evBoxOk 4 ⟨290, 291, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_162 :
    m5b_33b_evBoxOk 4 ⟨291, 292, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_163 :
    m5b_33b_evBoxOk 4 ⟨292, 293, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_164 :
    m5b_33b_evBoxOk 4 ⟨293, 294, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_165 :
    m5b_33b_evBoxOk 4 ⟨294, 295, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_166 :
    m5b_33b_evBoxOk 4 ⟨295, 296, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_167 :
    m5b_33b_evBoxOk 4 ⟨296, 297, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_168 :
    m5b_33b_evBoxOk 4 ⟨297, 298, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_169 :
    m5b_33b_evBoxOk 4 ⟨298, 299, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_170 :
    m5b_33b_evBoxOk 4 ⟨299, 300, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_171 :
    m5b_33b_evBoxOk 4 ⟨300, 301, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_172 :
    m5b_33b_evBoxOk 4 ⟨301, 302, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_173 :
    m5b_33b_evBoxOk 4 ⟨302, 303, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_174 :
    m5b_33b_evBoxOk 4 ⟨303, 304, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_175 :
    m5b_33b_evBoxOk 4 ⟨304, 305, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_176 :
    m5b_33b_evBoxOk 4 ⟨305, 306, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_177 :
    m5b_33b_evBoxOk 4 ⟨306, 307, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_178 :
    m5b_33b_evBoxOk 4 ⟨307, 308, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_179 :
    m5b_33b_evBoxOk 4 ⟨308, 309, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_180 :
    m5b_33b_evBoxOk 4 ⟨309, 310, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_181 :
    m5b_33b_evBoxOk 4 ⟨310, 311, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_182 :
    m5b_33b_evBoxOk 4 ⟨311, 312, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_183 :
    m5b_33b_evBoxOk 4 ⟨312, 313, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_184 :
    m5b_33b_evBoxOk 4 ⟨313, 314, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_185 :
    m5b_33b_evBoxOk 4 ⟨314, 315, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_186 :
    m5b_33b_evBoxOk 4 ⟨315, 316, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_187 :
    m5b_33b_evBoxOk 4 ⟨316, 317, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_188 :
    m5b_33b_evBoxOk 4 ⟨317, 318, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_189 :
    m5b_33b_evBoxOk 4 ⟨318, 319, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_190 :
    m5b_33b_evBoxOk 4 ⟨319, 320, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_191 :
    m5b_33b_evBoxOk 4 ⟨320, 321, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_192 :
    m5b_33b_evBoxOk 4 ⟨321, 322, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_193 :
    m5b_33b_evBoxOk 4 ⟨322, 323, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_194 :
    m5b_33b_evBoxOk 4 ⟨323, 324, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_195 :
    m5b_33b_evBoxOk 4 ⟨324, 325, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_196 :
    m5b_33b_evBoxOk 4 ⟨325, 326, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_197 :
    m5b_33b_evBoxOk 4 ⟨326, 327, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_198 :
    m5b_33b_evBoxOk 4 ⟨327, 328, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_199 :
    m5b_33b_evBoxOk 4 ⟨328, 329, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_200 :
    m5b_33b_evBoxOk 4 ⟨329, 330, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_201 :
    m5b_33b_evBoxOk 4 ⟨330, 331, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_202 :
    m5b_33b_evBoxOk 4 ⟨331, 332, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_203 :
    m5b_33b_evBoxOk 4 ⟨332, 333, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_204 :
    m5b_33b_evBoxOk 4 ⟨333, 334, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_205 :
    m5b_33b_evBoxOk 4 ⟨334, 335, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_206 :
    m5b_33b_evBoxOk 4 ⟨335, 336, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_207 :
    m5b_33b_evBoxOk 4 ⟨336, 337, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_208 :
    m5b_33b_evBoxOk 4 ⟨337, 338, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_209 :
    m5b_33b_evBoxOk 4 ⟨169, 170, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_210 :
    m5b_33b_evBoxOk 4 ⟨170, 171, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_211 :
    m5b_33b_evBoxOk 4 ⟨171, 172, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_212 :
    m5b_33b_evBoxOk 4 ⟨172, 173, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_213 :
    m5b_33b_evBoxOk 4 ⟨173, 174, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_214 :
    m5b_33b_evBoxOk 4 ⟨174, 175, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_215 :
    m5b_33b_evBoxOk 4 ⟨175, 176, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_216 :
    m5b_33b_evBoxOk 4 ⟨176, 177, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_217 :
    m5b_33b_evBoxOk 4 ⟨177, 178, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_218 :
    m5b_33b_evBoxOk 4 ⟨178, 179, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_219 :
    m5b_33b_evBoxOk 4 ⟨179, 180, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_220 :
    m5b_33b_evBoxOk 4 ⟨180, 181, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_221 :
    m5b_33b_evBoxOk 4 ⟨181, 182, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_222 :
    m5b_33b_evBoxOk 4 ⟨182, 183, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_223 :
    m5b_33b_evBoxOk 4 ⟨183, 184, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_224 :
    m5b_33b_evBoxOk 4 ⟨184, 185, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_225 :
    m5b_33b_evBoxOk 4 ⟨185, 187, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_226 :
    m5b_33b_evBoxOk 4 ⟨187, 189, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_227 :
    m5b_33b_evBoxOk 4 ⟨189, 191, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_228 :
    m5b_33b_evBoxOk 4 ⟨191, 193, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_229 :
    m5b_33b_evBoxOk 4 ⟨193, 195, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_230 :
    m5b_33b_evBoxOk 4 ⟨195, 197, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_231 :
    m5b_33b_evBoxOk 4 ⟨197, 199, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_232 :
    m5b_33b_evBoxOk 4 ⟨199, 201, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_233 :
    m5b_33b_evBoxOk 4 ⟨201, 203, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_234 :
    m5b_33b_evBoxOk 4 ⟨203, 205, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_235 :
    m5b_33b_evBoxOk 4 ⟨205, 207, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_236 :
    m5b_33b_evBoxOk 4 ⟨207, 209, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_237 :
    m5b_33b_evBoxOk 4 ⟨209, 211, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_238 :
    m5b_33b_evBoxOk 4 ⟨211, 213, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_239 :
    m5b_33b_evBoxOk 4 ⟨213, 215, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_240 :
    m5b_33b_evBoxOk 4 ⟨215, 217, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_241 :
    m5b_33b_evBoxOk 4 ⟨217, 219, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_242 :
    m5b_33b_evBoxOk 4 ⟨219, 223, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_243 :
    m5b_33b_evBoxOk 4 ⟨223, 227, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_244 :
    m5b_33b_evBoxOk 4 ⟨227, 231, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_245 :
    m5b_33b_evBoxOk 4 ⟨231, 235, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_246 :
    m5b_33b_evBoxOk 4 ⟨235, 239, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_247 :
    m5b_33b_evBoxOk 4 ⟨239, 243, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_248 :
    m5b_33b_evBoxOk 4 ⟨243, 247, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_249 :
    m5b_33b_evBoxOk 4 ⟨247, 251, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_250 :
    m5b_33b_evBoxOk 4 ⟨251, 255, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_251 :
    m5b_33b_evBoxOk 4 ⟨255, 259, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_252 :
    m5b_33b_evBoxOk 4 ⟨259, 263, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_253 :
    m5b_33b_evBoxOk 4 ⟨263, 267, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_254 :
    m5b_33b_evBoxOk 4 ⟨267, 271, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_255 :
    m5b_33b_evBoxOk 4 ⟨271, 275, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_256 :
    m5b_33b_evBoxOk 4 ⟨275, 279, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_257 :
    m5b_33b_evBoxOk 4 ⟨279, 283, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_258 :
    m5b_33b_evBoxOk 4 ⟨283, 287, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_259 :
    m5b_33b_evBoxOk 4 ⟨287, 295, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_260 :
    m5b_33b_evBoxOk 4 ⟨295, 303, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_261 :
    m5b_33b_evBoxOk 4 ⟨303, 311, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_262 :
    m5b_33b_evBoxOk 4 ⟨311, 319, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_263 :
    m5b_33b_evBoxOk 4 ⟨319, 327, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_264 :
    m5b_33b_evBoxOk 4 ⟨327, 335, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_265 :
    m5b_33b_evBoxOk 4 ⟨335, 343, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_266 :
    m5b_33b_evBoxOk 4 ⟨343, 351, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_267 :
    m5b_33b_evBoxOk 4 ⟨351, 359, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_268 :
    m5b_33b_evBoxOk 4 ⟨359, 367, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_269 :
    m5b_33b_evBoxOk 4 ⟨367, 375, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_270 :
    m5b_33b_evBoxOk 4 ⟨375, 383, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_271 :
    m5b_33b_evBoxOk 4 ⟨383, 391, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_272 :
    m5b_33b_evBoxOk 4 ⟨391, 399, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_273 :
    m5b_33b_evBoxOk 4 ⟨399, 407, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_274 :
    m5b_33b_evBoxOk 4 ⟨407, 415, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_275 :
    m5b_33b_evBoxOk 4 ⟨415, 423, 16, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_276 :
    m5b_33b_evBoxOk 4 ⟨423, 431, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_277 :
    m5b_33b_evBoxOk 4 ⟨431, 447, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_278 :
    m5b_33b_evBoxOk 4 ⟨447, 463, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_279 :
    m5b_33b_evBoxOk 4 ⟨463, 479, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_280 :
    m5b_33b_evBoxOk 4 ⟨479, 495, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_281 :
    m5b_33b_evBoxOk 4 ⟨495, 511, 16, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_282 :
    m5b_33b_evBoxOk 4 ⟨511, 527, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_283 :
    m5b_33b_evBoxOk 4 ⟨527, 543, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_284 :
    m5b_33b_evBoxOk 4 ⟨543, 559, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_285 :
    m5b_33b_evBoxOk 4 ⟨559, 575, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_286 :
    m5b_33b_evBoxOk 4 ⟨575, 591, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_287 :
    m5b_33b_evBoxOk 4 ⟨591, 607, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_288 :
    m5b_33b_evBoxOk 4 ⟨607, 623, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_289 :
    m5b_33b_evBoxOk 4 ⟨623, 639, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_290 :
    m5b_33b_evBoxOk 4 ⟨639, 655, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_291 :
    m5b_33b_evBoxOk 4 ⟨655, 671, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_292 :
    m5b_33b_evBoxOk 4 ⟨671, 687, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_293 :
    m5b_33b_evBoxOk 4 ⟨687, 703, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_294 :
    m5b_33b_evBoxOk 4 ⟨703, 719, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_295 :
    m5b_33b_evBoxOk 4 ⟨719, 735, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_296 :
    m5b_33b_evBoxOk 4 ⟨735, 767, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_297 :
    m5b_33b_evBoxOk 4 ⟨767, 768, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5b_33b_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_33b_m11 m5b_33b_m12 m5b_33b_m22
      m5b_33b_m11Col m5b_33b_m12Col m5b_33b_m22Col
      m5b_33b_hsI m5b_33b_hσI m5b_33b_heI
      4 48 1
      417 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_33b_m11 m5b_33b_m12 m5b_33b_m22
      m5b_33b_m11Col m5b_33b_m12Col m5b_33b_m22Col
      m5b_33b_hsI m5b_33b_hσI m5b_33b_heI
      4 48 1
      5 1 (m5b_33b_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_59 <|
  hr
private theorem m5b_33b_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_33b_m11 m5b_33b_m12 m5b_33b_m22
      m5b_33b_m11Col m5b_33b_m12Col m5b_33b_m22Col
      m5b_33b_hsI m5b_33b_hσI m5b_33b_heI
      4 48 1
      249 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_33b_m11 m5b_33b_m12 m5b_33b_m22
      m5b_33b_m11Col m5b_33b_m12Col m5b_33b_m22Col
      m5b_33b_hsI m5b_33b_hσI m5b_33b_heI
      4 48 1
      417 64 (m5b_33b_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_119 <|
  hr
private theorem m5b_33b_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_33b_m11 m5b_33b_m12 m5b_33b_m22
      m5b_33b_m11Col m5b_33b_m12Col m5b_33b_m22Col
      m5b_33b_hsI m5b_33b_hσI m5b_33b_heI
      4 48 1
      309 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_33b_m11 m5b_33b_m12 m5b_33b_m22
      m5b_33b_m11Col m5b_33b_m12Col m5b_33b_m22Col
      m5b_33b_hsI m5b_33b_hσI m5b_33b_heI
      4 48 1
      249 32 (m5b_33b_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_179 <|
  hr
private theorem m5b_33b_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_33b_m11 m5b_33b_m12 m5b_33b_m22
      m5b_33b_m11Col m5b_33b_m12Col m5b_33b_m22Col
      m5b_33b_hsI m5b_33b_hσI m5b_33b_heI
      4 48 1
      215 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_33b_m11 m5b_33b_m12 m5b_33b_m22
      m5b_33b_m11Col m5b_33b_m12Col m5b_33b_m22Col
      m5b_33b_hsI m5b_33b_hσI m5b_33b_heI
      4 48 1
      309 32 (m5b_33b_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_239 <|
  hr
private theorem m5b_33b_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_33b_m11 m5b_33b_m12 m5b_33b_m22
      m5b_33b_m11Col m5b_33b_m12Col m5b_33b_m22Col
      m5b_33b_hsI m5b_33b_hσI m5b_33b_heI
      4 48 1
      215 16 m5b_33b_ev4_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_33b_ev4_297 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m5b_33b_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_33b_m11 m5b_33b_m12 m5b_33b_m22
      m5b_33b_m11Col m5b_33b_m12Col m5b_33b_m22Col
      m5b_33b_hsI m5b_33b_hσI m5b_33b_heI
      4 48 1
      5 1 m5b_33b_ev4_boxes = true :=
  m5b_33b_ev4_ok_s0 <|
  m5b_33b_ev4_ok_s1 <|
  m5b_33b_ev4_ok_s2 <|
  m5b_33b_ev4_ok_s3 <|
  m5b_33b_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
