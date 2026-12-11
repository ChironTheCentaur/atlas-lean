/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiB02bCore

/-!
# Mixed Even Chunk 2 for `[0.512,0.5135]x[1.378125,1.38]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m7bbhb_02b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhb_02b_ev4_0 :
    m7bbhb_02b_evBoxOk 4 ⟨320, 321, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_1 :
    m7bbhb_02b_evBoxOk 4 ⟨321, 323, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_2 :
    m7bbhb_02b_evBoxOk 4 ⟨323, 325, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_3 :
    m7bbhb_02b_evBoxOk 4 ⟨325, 327, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_4 :
    m7bbhb_02b_evBoxOk 4 ⟨327, 329, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_5 :
    m7bbhb_02b_evBoxOk 4 ⟨329, 331, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_6 :
    m7bbhb_02b_evBoxOk 4 ⟨331, 333, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_7 :
    m7bbhb_02b_evBoxOk 4 ⟨333, 335, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_8 :
    m7bbhb_02b_evBoxOk 4 ⟨335, 336, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_9 :
    m7bbhb_02b_evBoxOk 4 ⟨336, 337, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_10 :
    m7bbhb_02b_evBoxOk 4 ⟨337, 338, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_11 :
    m7bbhb_02b_evBoxOk 4 ⟨338, 339, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_12 :
    m7bbhb_02b_evBoxOk 4 ⟨339, 340, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_13 :
    m7bbhb_02b_evBoxOk 4 ⟨340, 341, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_14 :
    m7bbhb_02b_evBoxOk 4 ⟨341, 342, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_15 :
    m7bbhb_02b_evBoxOk 4 ⟨342, 343, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_16 :
    m7bbhb_02b_evBoxOk 4 ⟨343, 344, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_17 :
    m7bbhb_02b_evBoxOk 4 ⟨688, 689, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_18 :
    m7bbhb_02b_evBoxOk 4 ⟨689, 690, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_19 :
    m7bbhb_02b_evBoxOk 4 ⟨690, 691, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_20 :
    m7bbhb_02b_evBoxOk 4 ⟨691, 692, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_21 :
    m7bbhb_02b_evBoxOk 4 ⟨692, 693, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_22 :
    m7bbhb_02b_evBoxOk 4 ⟨693, 694, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_23 :
    m7bbhb_02b_evBoxOk 4 ⟨694, 695, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_24 :
    m7bbhb_02b_evBoxOk 4 ⟨695, 696, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_25 :
    m7bbhb_02b_evBoxOk 4 ⟨696, 697, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_26 :
    m7bbhb_02b_evBoxOk 4 ⟨697, 698, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_27 :
    m7bbhb_02b_evBoxOk 4 ⟨698, 699, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_28 :
    m7bbhb_02b_evBoxOk 4 ⟨699, 700, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_29 :
    m7bbhb_02b_evBoxOk 4 ⟨700, 701, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_30 :
    m7bbhb_02b_evBoxOk 4 ⟨701, 702, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_31 :
    m7bbhb_02b_evBoxOk 4 ⟨351, 352, 64, 22, 8, 2⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_32 :
    m7bbhb_02b_evBoxOk 4 ⟨352, 353, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_33 :
    m7bbhb_02b_evBoxOk 4 ⟨353, 354, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_34 :
    m7bbhb_02b_evBoxOk 4 ⟨354, 355, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_35 :
    m7bbhb_02b_evBoxOk 4 ⟨355, 356, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_36 :
    m7bbhb_02b_evBoxOk 4 ⟨356, 357, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_37 :
    m7bbhb_02b_evBoxOk 4 ⟨357, 358, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_38 :
    m7bbhb_02b_evBoxOk 4 ⟨358, 359, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_39 :
    m7bbhb_02b_evBoxOk 4 ⟨359, 360, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_40 :
    m7bbhb_02b_evBoxOk 4 ⟨360, 361, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_41 :
    m7bbhb_02b_evBoxOk 4 ⟨361, 362, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_42 :
    m7bbhb_02b_evBoxOk 4 ⟨362, 363, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_43 :
    m7bbhb_02b_evBoxOk 4 ⟨363, 364, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_44 :
    m7bbhb_02b_evBoxOk 4 ⟨364, 365, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_45 :
    m7bbhb_02b_evBoxOk 4 ⟨365, 367, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_46 :
    m7bbhb_02b_evBoxOk 4 ⟨367, 369, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_47 :
    m7bbhb_02b_evBoxOk 4 ⟨369, 371, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_48 :
    m7bbhb_02b_evBoxOk 4 ⟨371, 373, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_49 :
    m7bbhb_02b_evBoxOk 4 ⟨373, 375, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_50 :
    m7bbhb_02b_evBoxOk 4 ⟨375, 377, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_51 :
    m7bbhb_02b_evBoxOk 4 ⟨377, 379, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_52 :
    m7bbhb_02b_evBoxOk 4 ⟨379, 381, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_53 :
    m7bbhb_02b_evBoxOk 4 ⟨381, 383, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_54 :
    m7bbhb_02b_evBoxOk 4 ⟨383, 385, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_55 :
    m7bbhb_02b_evBoxOk 4 ⟨385, 387, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_56 :
    m7bbhb_02b_evBoxOk 4 ⟨387, 389, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_57 :
    m7bbhb_02b_evBoxOk 4 ⟨389, 391, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_58 :
    m7bbhb_02b_evBoxOk 4 ⟨391, 393, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_59 :
    m7bbhb_02b_evBoxOk 4 ⟨393, 395, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_60 :
    m7bbhb_02b_evBoxOk 4 ⟨395, 397, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_61 :
    m7bbhb_02b_evBoxOk 4 ⟨397, 399, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_62 :
    m7bbhb_02b_evBoxOk 4 ⟨399, 401, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_63 :
    m7bbhb_02b_evBoxOk 4 ⟨401, 403, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_64 :
    m7bbhb_02b_evBoxOk 4 ⟨403, 405, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_65 :
    m7bbhb_02b_evBoxOk 4 ⟨405, 407, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_66 :
    m7bbhb_02b_evBoxOk 4 ⟨407, 409, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_67 :
    m7bbhb_02b_evBoxOk 4 ⟨409, 411, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_68 :
    m7bbhb_02b_evBoxOk 4 ⟨411, 413, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_69 :
    m7bbhb_02b_evBoxOk 4 ⟨413, 415, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_70 :
    m7bbhb_02b_evBoxOk 4 ⟨415, 417, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_71 :
    m7bbhb_02b_evBoxOk 4 ⟨417, 419, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_72 :
    m7bbhb_02b_evBoxOk 4 ⟨419, 421, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_73 :
    m7bbhb_02b_evBoxOk 4 ⟨421, 423, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_74 :
    m7bbhb_02b_evBoxOk 4 ⟨423, 425, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_75 :
    m7bbhb_02b_evBoxOk 4 ⟨425, 427, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_76 :
    m7bbhb_02b_evBoxOk 4 ⟨427, 429, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_77 :
    m7bbhb_02b_evBoxOk 4 ⟨429, 431, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_78 :
    m7bbhb_02b_evBoxOk 4 ⟨431, 433, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_79 :
    m7bbhb_02b_evBoxOk 4 ⟨433, 435, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_80 :
    m7bbhb_02b_evBoxOk 4 ⟨435, 437, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_81 :
    m7bbhb_02b_evBoxOk 4 ⟨437, 439, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_82 :
    m7bbhb_02b_evBoxOk 4 ⟨439, 441, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_83 :
    m7bbhb_02b_evBoxOk 4 ⟨441, 443, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_84 :
    m7bbhb_02b_evBoxOk 4 ⟨443, 445, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_85 :
    m7bbhb_02b_evBoxOk 4 ⟨445, 447, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_86 :
    m7bbhb_02b_evBoxOk 4 ⟨447, 449, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_87 :
    m7bbhb_02b_evBoxOk 4 ⟨449, 451, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_88 :
    m7bbhb_02b_evBoxOk 4 ⟨451, 452, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_89 :
    m7bbhb_02b_evBoxOk 4 ⟨452, 453, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_90 :
    m7bbhb_02b_evBoxOk 4 ⟨453, 454, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_91 :
    m7bbhb_02b_evBoxOk 4 ⟨454, 455, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_92 :
    m7bbhb_02b_evBoxOk 4 ⟨455, 456, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_93 :
    m7bbhb_02b_evBoxOk 4 ⟨456, 457, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_94 :
    m7bbhb_02b_evBoxOk 4 ⟨457, 458, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_95 :
    m7bbhb_02b_evBoxOk 4 ⟨458, 459, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_96 :
    m7bbhb_02b_evBoxOk 4 ⟨459, 460, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_97 :
    m7bbhb_02b_evBoxOk 4 ⟨460, 461, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_98 :
    m7bbhb_02b_evBoxOk 4 ⟨461, 462, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_99 :
    m7bbhb_02b_evBoxOk 4 ⟨462, 463, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_100 :
    m7bbhb_02b_evBoxOk 4 ⟨463, 464, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_101 :
    m7bbhb_02b_evBoxOk 4 ⟨464, 465, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_102 :
    m7bbhb_02b_evBoxOk 4 ⟨465, 466, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_103 :
    m7bbhb_02b_evBoxOk 4 ⟨466, 467, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_104 :
    m7bbhb_02b_evBoxOk 4 ⟨467, 468, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_105 :
    m7bbhb_02b_evBoxOk 4 ⟨468, 469, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_106 :
    m7bbhb_02b_evBoxOk 4 ⟨469, 470, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_107 :
    m7bbhb_02b_evBoxOk 4 ⟨470, 471, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_108 :
    m7bbhb_02b_evBoxOk 4 ⟨471, 472, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_109 :
    m7bbhb_02b_evBoxOk 4 ⟨472, 473, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_110 :
    m7bbhb_02b_evBoxOk 4 ⟨473, 474, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_111 :
    m7bbhb_02b_evBoxOk 4 ⟨474, 475, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_112 :
    m7bbhb_02b_evBoxOk 4 ⟨475, 476, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_113 :
    m7bbhb_02b_evBoxOk 4 ⟨476, 477, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_114 :
    m7bbhb_02b_evBoxOk 4 ⟨477, 478, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_115 :
    m7bbhb_02b_evBoxOk 4 ⟨478, 479, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_116 :
    m7bbhb_02b_evBoxOk 4 ⟨479, 480, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_117 :
    m7bbhb_02b_evBoxOk 4 ⟨480, 481, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_118 :
    m7bbhb_02b_evBoxOk 4 ⟨481, 482, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_119 :
    m7bbhb_02b_evBoxOk 4 ⟨482, 483, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_120 :
    m7bbhb_02b_evBoxOk 4 ⟨483, 484, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_121 :
    m7bbhb_02b_evBoxOk 4 ⟨484, 485, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_122 :
    m7bbhb_02b_evBoxOk 4 ⟨485, 486, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_123 :
    m7bbhb_02b_evBoxOk 4 ⟨486, 487, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_124 :
    m7bbhb_02b_evBoxOk 4 ⟨487, 488, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_125 :
    m7bbhb_02b_evBoxOk 4 ⟨488, 489, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_126 :
    m7bbhb_02b_evBoxOk 4 ⟨489, 490, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_127 :
    m7bbhb_02b_evBoxOk 4 ⟨490, 491, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_128 :
    m7bbhb_02b_evBoxOk 4 ⟨491, 492, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_129 :
    m7bbhb_02b_evBoxOk 4 ⟨492, 493, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_130 :
    m7bbhb_02b_evBoxOk 4 ⟨493, 494, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_131 :
    m7bbhb_02b_evBoxOk 4 ⟨494, 495, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_132 :
    m7bbhb_02b_evBoxOk 4 ⟨495, 496, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_133 :
    m7bbhb_02b_evBoxOk 4 ⟨496, 497, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_134 :
    m7bbhb_02b_evBoxOk 4 ⟨497, 498, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_135 :
    m7bbhb_02b_evBoxOk 4 ⟨498, 499, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_136 :
    m7bbhb_02b_evBoxOk 4 ⟨499, 500, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_137 :
    m7bbhb_02b_evBoxOk 4 ⟨500, 501, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_138 :
    m7bbhb_02b_evBoxOk 4 ⟨501, 502, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_139 :
    m7bbhb_02b_evBoxOk 4 ⟨502, 503, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_140 :
    m7bbhb_02b_evBoxOk 4 ⟨503, 504, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_141 :
    m7bbhb_02b_evBoxOk 4 ⟨504, 505, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_142 :
    m7bbhb_02b_evBoxOk 4 ⟨505, 506, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_143 :
    m7bbhb_02b_evBoxOk 4 ⟨506, 507, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_144 :
    m7bbhb_02b_evBoxOk 4 ⟨507, 508, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_145 :
    m7bbhb_02b_evBoxOk 4 ⟨508, 509, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_146 :
    m7bbhb_02b_evBoxOk 4 ⟨509, 510, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_147 :
    m7bbhb_02b_evBoxOk 4 ⟨510, 511, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_148 :
    m7bbhb_02b_evBoxOk 4 ⟨511, 512, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_149 :
    m7bbhb_02b_evBoxOk 4 ⟨512, 513, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_150 :
    m7bbhb_02b_evBoxOk 4 ⟨513, 514, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_151 :
    m7bbhb_02b_evBoxOk 4 ⟨514, 515, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_152 :
    m7bbhb_02b_evBoxOk 4 ⟨515, 516, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_153 :
    m7bbhb_02b_evBoxOk 4 ⟨516, 517, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_154 :
    m7bbhb_02b_evBoxOk 4 ⟨517, 518, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_155 :
    m7bbhb_02b_evBoxOk 4 ⟨518, 519, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_156 :
    m7bbhb_02b_evBoxOk 4 ⟨519, 520, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_157 :
    m7bbhb_02b_evBoxOk 4 ⟨520, 521, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_158 :
    m7bbhb_02b_evBoxOk 4 ⟨521, 522, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_159 :
    m7bbhb_02b_evBoxOk 4 ⟨522, 523, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_160 :
    m7bbhb_02b_evBoxOk 4 ⟨523, 524, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_161 :
    m7bbhb_02b_evBoxOk 4 ⟨524, 525, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_162 :
    m7bbhb_02b_evBoxOk 4 ⟨525, 526, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_163 :
    m7bbhb_02b_evBoxOk 4 ⟨526, 527, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_164 :
    m7bbhb_02b_evBoxOk 4 ⟨527, 528, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_165 :
    m7bbhb_02b_evBoxOk 4 ⟨528, 529, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_166 :
    m7bbhb_02b_evBoxOk 4 ⟨529, 530, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_167 :
    m7bbhb_02b_evBoxOk 4 ⟨530, 531, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_168 :
    m7bbhb_02b_evBoxOk 4 ⟨531, 532, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_169 :
    m7bbhb_02b_evBoxOk 4 ⟨532, 533, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_170 :
    m7bbhb_02b_evBoxOk 4 ⟨533, 534, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_171 :
    m7bbhb_02b_evBoxOk 4 ⟨534, 535, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_172 :
    m7bbhb_02b_evBoxOk 4 ⟨535, 536, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_173 :
    m7bbhb_02b_evBoxOk 4 ⟨536, 537, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_174 :
    m7bbhb_02b_evBoxOk 4 ⟨537, 538, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_175 :
    m7bbhb_02b_evBoxOk 4 ⟨538, 539, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_176 :
    m7bbhb_02b_evBoxOk 4 ⟨539, 540, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_177 :
    m7bbhb_02b_evBoxOk 4 ⟨540, 541, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_178 :
    m7bbhb_02b_evBoxOk 4 ⟨541, 542, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_179 :
    m7bbhb_02b_evBoxOk 4 ⟨542, 543, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_180 :
    m7bbhb_02b_evBoxOk 4 ⟨543, 545, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_181 :
    m7bbhb_02b_evBoxOk 4 ⟨545, 547, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_182 :
    m7bbhb_02b_evBoxOk 4 ⟨547, 549, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_183 :
    m7bbhb_02b_evBoxOk 4 ⟨549, 551, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_184 :
    m7bbhb_02b_evBoxOk 4 ⟨551, 553, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_185 :
    m7bbhb_02b_evBoxOk 4 ⟨553, 555, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_186 :
    m7bbhb_02b_evBoxOk 4 ⟨555, 557, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_187 :
    m7bbhb_02b_evBoxOk 4 ⟨557, 559, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_188 :
    m7bbhb_02b_evBoxOk 4 ⟨559, 561, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_189 :
    m7bbhb_02b_evBoxOk 4 ⟨561, 563, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_190 :
    m7bbhb_02b_evBoxOk 4 ⟨563, 565, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_191 :
    m7bbhb_02b_evBoxOk 4 ⟨565, 567, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_192 :
    m7bbhb_02b_evBoxOk 4 ⟨567, 569, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_193 :
    m7bbhb_02b_evBoxOk 4 ⟨569, 571, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_194 :
    m7bbhb_02b_evBoxOk 4 ⟨571, 573, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_195 :
    m7bbhb_02b_evBoxOk 4 ⟨573, 575, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_196 :
    m7bbhb_02b_evBoxOk 4 ⟨575, 577, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_197 :
    m7bbhb_02b_evBoxOk 4 ⟨577, 579, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_198 :
    m7bbhb_02b_evBoxOk 4 ⟨579, 581, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_199 :
    m7bbhb_02b_evBoxOk 4 ⟨581, 583, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_200 :
    m7bbhb_02b_evBoxOk 4 ⟨583, 585, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_201 :
    m7bbhb_02b_evBoxOk 4 ⟨585, 587, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_202 :
    m7bbhb_02b_evBoxOk 4 ⟨587, 589, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_203 :
    m7bbhb_02b_evBoxOk 4 ⟨589, 591, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_204 :
    m7bbhb_02b_evBoxOk 4 ⟨591, 593, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_205 :
    m7bbhb_02b_evBoxOk 4 ⟨593, 595, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_206 :
    m7bbhb_02b_evBoxOk 4 ⟨595, 597, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_207 :
    m7bbhb_02b_evBoxOk 4 ⟨597, 599, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_208 :
    m7bbhb_02b_evBoxOk 4 ⟨599, 601, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_209 :
    m7bbhb_02b_evBoxOk 4 ⟨601, 603, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_210 :
    m7bbhb_02b_evBoxOk 4 ⟨603, 605, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_211 :
    m7bbhb_02b_evBoxOk 4 ⟨605, 607, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_212 :
    m7bbhb_02b_evBoxOk 4 ⟨607, 609, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_213 :
    m7bbhb_02b_evBoxOk 4 ⟨609, 611, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_214 :
    m7bbhb_02b_evBoxOk 4 ⟨611, 612, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_215 :
    m7bbhb_02b_evBoxOk 4 ⟨612, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_216 :
    m7bbhb_02b_evBoxOk 4 ⟨613, 614, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_217 :
    m7bbhb_02b_evBoxOk 4 ⟨614, 615, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_218 :
    m7bbhb_02b_evBoxOk 4 ⟨615, 616, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_219 :
    m7bbhb_02b_evBoxOk 4 ⟨616, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_220 :
    m7bbhb_02b_evBoxOk 4 ⟨617, 618, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_221 :
    m7bbhb_02b_evBoxOk 4 ⟨618, 619, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_222 :
    m7bbhb_02b_evBoxOk 4 ⟨619, 620, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_223 :
    m7bbhb_02b_evBoxOk 4 ⟨620, 621, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_224 :
    m7bbhb_02b_evBoxOk 4 ⟨621, 622, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_225 :
    m7bbhb_02b_evBoxOk 4 ⟨622, 623, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_226 :
    m7bbhb_02b_evBoxOk 4 ⟨623, 624, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_227 :
    m7bbhb_02b_evBoxOk 4 ⟨624, 625, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_228 :
    m7bbhb_02b_evBoxOk 4 ⟨625, 626, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_229 :
    m7bbhb_02b_evBoxOk 4 ⟨626, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_230 :
    m7bbhb_02b_evBoxOk 4 ⟨627, 628, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_231 :
    m7bbhb_02b_evBoxOk 4 ⟨628, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_232 :
    m7bbhb_02b_evBoxOk 4 ⟨629, 630, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_233 :
    m7bbhb_02b_evBoxOk 4 ⟨630, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_234 :
    m7bbhb_02b_evBoxOk 4 ⟨631, 632, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_235 :
    m7bbhb_02b_evBoxOk 4 ⟨632, 633, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_236 :
    m7bbhb_02b_evBoxOk 4 ⟨633, 634, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_237 :
    m7bbhb_02b_evBoxOk 4 ⟨634, 635, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_238 :
    m7bbhb_02b_evBoxOk 4 ⟨635, 636, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_239 :
    m7bbhb_02b_evBoxOk 4 ⟨636, 637, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_240 :
    m7bbhb_02b_evBoxOk 4 ⟨637, 638, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_241 :
    m7bbhb_02b_evBoxOk 4 ⟨638, 639, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_242 :
    m7bbhb_02b_evBoxOk 4 ⟨639, 640, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_243 :
    m7bbhb_02b_evBoxOk 4 ⟨640, 641, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_244 :
    m7bbhb_02b_evBoxOk 4 ⟨641, 642, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_245 :
    m7bbhb_02b_evBoxOk 4 ⟨642, 643, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_246 :
    m7bbhb_02b_evBoxOk 4 ⟨643, 644, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_247 :
    m7bbhb_02b_evBoxOk 4 ⟨644, 645, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_248 :
    m7bbhb_02b_evBoxOk 4 ⟨645, 646, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_249 :
    m7bbhb_02b_evBoxOk 4 ⟨646, 647, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_250 :
    m7bbhb_02b_evBoxOk 4 ⟨647, 648, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_251 :
    m7bbhb_02b_evBoxOk 4 ⟨648, 649, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_252 :
    m7bbhb_02b_evBoxOk 4 ⟨649, 650, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_253 :
    m7bbhb_02b_evBoxOk 4 ⟨650, 651, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_254 :
    m7bbhb_02b_evBoxOk 4 ⟨651, 652, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_255 :
    m7bbhb_02b_evBoxOk 4 ⟨652, 653, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_256 :
    m7bbhb_02b_evBoxOk 4 ⟨653, 654, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_257 :
    m7bbhb_02b_evBoxOk 4 ⟨654, 655, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_258 :
    m7bbhb_02b_evBoxOk 4 ⟨655, 656, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_259 :
    m7bbhb_02b_evBoxOk 4 ⟨656, 657, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_260 :
    m7bbhb_02b_evBoxOk 4 ⟨657, 658, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_261 :
    m7bbhb_02b_evBoxOk 4 ⟨658, 659, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_262 :
    m7bbhb_02b_evBoxOk 4 ⟨659, 660, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_263 :
    m7bbhb_02b_evBoxOk 4 ⟨660, 661, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_264 :
    m7bbhb_02b_evBoxOk 4 ⟨661, 662, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_265 :
    m7bbhb_02b_evBoxOk 4 ⟨662, 663, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_266 :
    m7bbhb_02b_evBoxOk 4 ⟨663, 664, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_267 :
    m7bbhb_02b_evBoxOk 4 ⟨664, 665, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_268 :
    m7bbhb_02b_evBoxOk 4 ⟨665, 666, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_269 :
    m7bbhb_02b_evBoxOk 4 ⟨666, 667, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_270 :
    m7bbhb_02b_evBoxOk 4 ⟨667, 668, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_271 :
    m7bbhb_02b_evBoxOk 4 ⟨668, 669, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_272 :
    m7bbhb_02b_evBoxOk 4 ⟨669, 670, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_273 :
    m7bbhb_02b_evBoxOk 4 ⟨670, 671, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_274 :
    m7bbhb_02b_evBoxOk 4 ⟨671, 672, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_275 :
    m7bbhb_02b_evBoxOk 4 ⟨672, 673, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_276 :
    m7bbhb_02b_evBoxOk 4 ⟨673, 674, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_277 :
    m7bbhb_02b_evBoxOk 4 ⟨674, 675, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_278 :
    m7bbhb_02b_evBoxOk 4 ⟨675, 676, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_279 :
    m7bbhb_02b_evBoxOk 4 ⟨676, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_280 :
    m7bbhb_02b_evBoxOk 4 ⟨677, 678, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_281 :
    m7bbhb_02b_evBoxOk 4 ⟨678, 679, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_282 :
    m7bbhb_02b_evBoxOk 4 ⟨679, 680, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_283 :
    m7bbhb_02b_evBoxOk 4 ⟨340, 341, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_284 :
    m7bbhb_02b_evBoxOk 4 ⟨341, 342, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_285 :
    m7bbhb_02b_evBoxOk 4 ⟨342, 343, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_286 :
    m7bbhb_02b_evBoxOk 4 ⟨343, 344, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_287 :
    m7bbhb_02b_evBoxOk 4 ⟨344, 345, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_288 :
    m7bbhb_02b_evBoxOk 4 ⟨345, 346, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_289 :
    m7bbhb_02b_evBoxOk 4 ⟨346, 347, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_290 :
    m7bbhb_02b_evBoxOk 4 ⟨347, 348, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_291 :
    m7bbhb_02b_evBoxOk 4 ⟨348, 349, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_292 :
    m7bbhb_02b_evBoxOk 4 ⟨349, 350, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_293 :
    m7bbhb_02b_evBoxOk 4 ⟨350, 351, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_294 :
    m7bbhb_02b_evBoxOk 4 ⟨351, 352, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_295 :
    m7bbhb_02b_evBoxOk 4 ⟨352, 353, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_296 :
    m7bbhb_02b_evBoxOk 4 ⟨353, 354, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_297 :
    m7bbhb_02b_evBoxOk 4 ⟨354, 355, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_298 :
    m7bbhb_02b_evBoxOk 4 ⟨355, 356, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_299 :
    m7bbhb_02b_evBoxOk 4 ⟨356, 357, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_300 :
    m7bbhb_02b_evBoxOk 4 ⟨357, 358, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_301 :
    m7bbhb_02b_evBoxOk 4 ⟨358, 359, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_302 :
    m7bbhb_02b_evBoxOk 4 ⟨359, 360, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_303 :
    m7bbhb_02b_evBoxOk 4 ⟨180, 181, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_304 :
    m7bbhb_02b_evBoxOk 4 ⟨181, 182, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_305 :
    m7bbhb_02b_evBoxOk 4 ⟨182, 183, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_306 :
    m7bbhb_02b_evBoxOk 4 ⟨183, 184, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_307 :
    m7bbhb_02b_evBoxOk 4 ⟨184, 185, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_308 :
    m7bbhb_02b_evBoxOk 4 ⟨185, 186, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_309 :
    m7bbhb_02b_evBoxOk 4 ⟨186, 187, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_310 :
    m7bbhb_02b_evBoxOk 4 ⟨187, 188, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_311 :
    m7bbhb_02b_evBoxOk 4 ⟨188, 189, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_312 :
    m7bbhb_02b_evBoxOk 4 ⟨189, 190, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_313 :
    m7bbhb_02b_evBoxOk 4 ⟨190, 191, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_314 :
    m7bbhb_02b_evBoxOk 4 ⟨191, 192, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_315 :
    m7bbhb_02b_evBoxOk 4 ⟨192, 193, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_316 :
    m7bbhb_02b_evBoxOk 4 ⟨193, 194, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_317 :
    m7bbhb_02b_evBoxOk 4 ⟨194, 195, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_318 :
    m7bbhb_02b_evBoxOk 4 ⟨195, 196, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_319 :
    m7bbhb_02b_evBoxOk 4 ⟨196, 197, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_320 :
    m7bbhb_02b_evBoxOk 4 ⟨197, 198, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_321 :
    m7bbhb_02b_evBoxOk 4 ⟨198, 199, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_322 :
    m7bbhb_02b_evBoxOk 4 ⟨199, 201, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_323 :
    m7bbhb_02b_evBoxOk 4 ⟨201, 203, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_324 :
    m7bbhb_02b_evBoxOk 4 ⟨203, 205, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_325 :
    m7bbhb_02b_evBoxOk 4 ⟨205, 207, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_326 :
    m7bbhb_02b_evBoxOk 4 ⟨207, 209, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_327 :
    m7bbhb_02b_evBoxOk 4 ⟨209, 211, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_328 :
    m7bbhb_02b_evBoxOk 4 ⟨211, 213, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_329 :
    m7bbhb_02b_evBoxOk 4 ⟨213, 215, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_330 :
    m7bbhb_02b_evBoxOk 4 ⟨215, 217, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_331 :
    m7bbhb_02b_evBoxOk 4 ⟨217, 219, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_332 :
    m7bbhb_02b_evBoxOk 4 ⟨219, 221, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_333 :
    m7bbhb_02b_evBoxOk 4 ⟨221, 223, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_334 :
    m7bbhb_02b_evBoxOk 4 ⟨223, 225, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_335 :
    m7bbhb_02b_evBoxOk 4 ⟨225, 227, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_336 :
    m7bbhb_02b_evBoxOk 4 ⟨227, 229, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_337 :
    m7bbhb_02b_evBoxOk 4 ⟨229, 231, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_338 :
    m7bbhb_02b_evBoxOk 4 ⟨231, 233, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_339 :
    m7bbhb_02b_evBoxOk 4 ⟨233, 235, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_340 :
    m7bbhb_02b_evBoxOk 4 ⟨235, 237, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_341 :
    m7bbhb_02b_evBoxOk 4 ⟨237, 241, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_342 :
    m7bbhb_02b_evBoxOk 4 ⟨241, 245, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_343 :
    m7bbhb_02b_evBoxOk 4 ⟨245, 249, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_344 :
    m7bbhb_02b_evBoxOk 4 ⟨249, 253, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_345 :
    m7bbhb_02b_evBoxOk 4 ⟨253, 257, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_346 :
    m7bbhb_02b_evBoxOk 4 ⟨257, 261, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_347 :
    m7bbhb_02b_evBoxOk 4 ⟨261, 265, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_348 :
    m7bbhb_02b_evBoxOk 4 ⟨265, 269, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_349 :
    m7bbhb_02b_evBoxOk 4 ⟨269, 273, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_350 :
    m7bbhb_02b_evBoxOk 4 ⟨273, 277, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_351 :
    m7bbhb_02b_evBoxOk 4 ⟨277, 281, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_352 :
    m7bbhb_02b_evBoxOk 4 ⟨281, 285, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_353 :
    m7bbhb_02b_evBoxOk 4 ⟨285, 289, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_354 :
    m7bbhb_02b_evBoxOk 4 ⟨289, 293, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_355 :
    m7bbhb_02b_evBoxOk 4 ⟨293, 297, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_356 :
    m7bbhb_02b_evBoxOk 4 ⟨297, 301, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_357 :
    m7bbhb_02b_evBoxOk 4 ⟨301, 305, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_358 :
    m7bbhb_02b_evBoxOk 4 ⟨305, 309, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_359 :
    m7bbhb_02b_evBoxOk 4 ⟨309, 313, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_360 :
    m7bbhb_02b_evBoxOk 4 ⟨313, 321, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_361 :
    m7bbhb_02b_evBoxOk 4 ⟨321, 329, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_362 :
    m7bbhb_02b_evBoxOk 4 ⟨329, 337, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_363 :
    m7bbhb_02b_evBoxOk 4 ⟨337, 345, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_364 :
    m7bbhb_02b_evBoxOk 4 ⟨345, 353, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_365 :
    m7bbhb_02b_evBoxOk 4 ⟨353, 361, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_366 :
    m7bbhb_02b_evBoxOk 4 ⟨361, 369, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_367 :
    m7bbhb_02b_evBoxOk 4 ⟨369, 377, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_368 :
    m7bbhb_02b_evBoxOk 4 ⟨377, 385, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_369 :
    m7bbhb_02b_evBoxOk 4 ⟨385, 393, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_370 :
    m7bbhb_02b_evBoxOk 4 ⟨393, 401, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_371 :
    m7bbhb_02b_evBoxOk 4 ⟨401, 409, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_372 :
    m7bbhb_02b_evBoxOk 4 ⟨409, 417, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_373 :
    m7bbhb_02b_evBoxOk 4 ⟨417, 425, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_374 :
    m7bbhb_02b_evBoxOk 4 ⟨425, 433, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_375 :
    m7bbhb_02b_evBoxOk 4 ⟨433, 441, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_376 :
    m7bbhb_02b_evBoxOk 4 ⟨441, 449, 16, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_377 :
    m7bbhb_02b_evBoxOk 4 ⟨449, 457, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_378 :
    m7bbhb_02b_evBoxOk 4 ⟨457, 465, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_379 :
    m7bbhb_02b_evBoxOk 4 ⟨465, 481, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_380 :
    m7bbhb_02b_evBoxOk 4 ⟨481, 497, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_381 :
    m7bbhb_02b_evBoxOk 4 ⟨497, 513, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_382 :
    m7bbhb_02b_evBoxOk 4 ⟨513, 529, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_383 :
    m7bbhb_02b_evBoxOk 4 ⟨529, 545, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_384 :
    m7bbhb_02b_evBoxOk 4 ⟨545, 561, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_385 :
    m7bbhb_02b_evBoxOk 4 ⟨561, 577, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_386 :
    m7bbhb_02b_evBoxOk 4 ⟨577, 593, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_387 :
    m7bbhb_02b_evBoxOk 4 ⟨593, 609, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_388 :
    m7bbhb_02b_evBoxOk 4 ⟨609, 625, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_389 :
    m7bbhb_02b_evBoxOk 4 ⟨625, 641, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_390 :
    m7bbhb_02b_evBoxOk 4 ⟨641, 657, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_391 :
    m7bbhb_02b_evBoxOk 4 ⟨657, 673, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_392 :
    m7bbhb_02b_evBoxOk 4 ⟨673, 689, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_393 :
    m7bbhb_02b_evBoxOk 4 ⟨689, 705, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_394 :
    m7bbhb_02b_evBoxOk 4 ⟨705, 721, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_395 :
    m7bbhb_02b_evBoxOk 4 ⟨721, 737, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_396 :
    m7bbhb_02b_evBoxOk 4 ⟨1474, 1505, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_397 :
    m7bbhb_02b_evBoxOk 4 ⟨1505, 1536, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      4 48 1
      395 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      4 48 1
      5 1 (m7bbhb_02b_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_59 <|
  hr
private theorem m7bbhb_02b_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      4 48 1
      483 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      4 48 1
      395 64 (m7bbhb_02b_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_119 <|
  hr
private theorem m7bbhb_02b_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      4 48 1
      543 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      4 48 1
      483 64 (m7bbhb_02b_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_179 <|
  hr
private theorem m7bbhb_02b_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      4 48 1
      637 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      4 48 1
      543 64 (m7bbhb_02b_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_239 <|
  hr
private theorem m7bbhb_02b_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      4 48 1
      357 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      4 48 1
      637 64 (m7bbhb_02b_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_299 <|
  hr
private theorem m7bbhb_02b_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      4 48 1
      313 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      4 48 1
      357 32 (m7bbhb_02b_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_359 <|
  hr
private theorem m7bbhb_02b_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      4 48 1
      313 16 m7bbhb_02b_ev4_boxes_c6 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev4_397 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m7bbhb_02b_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      4 48 1
      5 1 m7bbhb_02b_ev4_boxes = true :=
  m7bbhb_02b_ev4_ok_s0 <|
  m7bbhb_02b_ev4_ok_s1 <|
  m7bbhb_02b_ev4_ok_s2 <|
  m7bbhb_02b_ev4_ok_s3 <|
  m7bbhb_02b_ev4_ok_s4 <|
  m7bbhb_02b_ev4_ok_s5 <|
  m7bbhb_02b_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
