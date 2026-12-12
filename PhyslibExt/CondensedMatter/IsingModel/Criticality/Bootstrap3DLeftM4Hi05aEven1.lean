/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi05aCore

/-!
# Mixed Even Chunk 1 for `[0.507,0.5075]x[1.2625,1.26625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `m4hi_05a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_05a_ev2_0 :
    m4hi_05a_evBoxOk 2 ⟨192, 193, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_1 :
    m4hi_05a_evBoxOk 2 ⟨193, 195, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_2 :
    m4hi_05a_evBoxOk 2 ⟨195, 197, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_3 :
    m4hi_05a_evBoxOk 2 ⟨197, 199, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_4 :
    m4hi_05a_evBoxOk 2 ⟨199, 201, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_5 :
    m4hi_05a_evBoxOk 2 ⟨201, 203, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_6 :
    m4hi_05a_evBoxOk 2 ⟨203, 205, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_7 :
    m4hi_05a_evBoxOk 2 ⟨205, 207, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_8 :
    m4hi_05a_evBoxOk 2 ⟨207, 211, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_9 :
    m4hi_05a_evBoxOk 2 ⟨211, 215, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_10 :
    m4hi_05a_evBoxOk 2 ⟨215, 219, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_11 :
    m4hi_05a_evBoxOk 2 ⟨219, 223, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_12 :
    m4hi_05a_evBoxOk 2 ⟨223, 227, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_13 :
    m4hi_05a_evBoxOk 2 ⟨227, 231, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_14 :
    m4hi_05a_evBoxOk 2 ⟨231, 235, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_15 :
    m4hi_05a_evBoxOk 2 ⟨235, 239, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_16 :
    m4hi_05a_evBoxOk 2 ⟨239, 243, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_17 :
    m4hi_05a_evBoxOk 2 ⟨243, 247, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_18 :
    m4hi_05a_evBoxOk 2 ⟨247, 251, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_19 :
    m4hi_05a_evBoxOk 2 ⟨251, 255, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_20 :
    m4hi_05a_evBoxOk 2 ⟨255, 257, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_21 :
    m4hi_05a_evBoxOk 2 ⟨257, 259, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_22 :
    m4hi_05a_evBoxOk 2 ⟨259, 261, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_23 :
    m4hi_05a_evBoxOk 2 ⟨261, 263, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_24 :
    m4hi_05a_evBoxOk 2 ⟨263, 265, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_25 :
    m4hi_05a_evBoxOk 2 ⟨265, 267, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_26 :
    m4hi_05a_evBoxOk 2 ⟨267, 269, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_27 :
    m4hi_05a_evBoxOk 2 ⟨269, 271, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_28 :
    m4hi_05a_evBoxOk 2 ⟨271, 273, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_29 :
    m4hi_05a_evBoxOk 2 ⟨273, 275, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_30 :
    m4hi_05a_evBoxOk 2 ⟨275, 277, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_31 :
    m4hi_05a_evBoxOk 2 ⟨277, 279, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_32 :
    m4hi_05a_evBoxOk 2 ⟨279, 281, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_33 :
    m4hi_05a_evBoxOk 2 ⟨281, 283, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_34 :
    m4hi_05a_evBoxOk 2 ⟨283, 285, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_35 :
    m4hi_05a_evBoxOk 2 ⟨285, 287, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_36 :
    m4hi_05a_evBoxOk 2 ⟨287, 289, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_37 :
    m4hi_05a_evBoxOk 2 ⟨289, 291, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_38 :
    m4hi_05a_evBoxOk 2 ⟨291, 293, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_39 :
    m4hi_05a_evBoxOk 2 ⟨293, 295, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_40 :
    m4hi_05a_evBoxOk 2 ⟨295, 297, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_41 :
    m4hi_05a_evBoxOk 2 ⟨297, 299, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_42 :
    m4hi_05a_evBoxOk 2 ⟨299, 301, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_43 :
    m4hi_05a_evBoxOk 2 ⟨301, 303, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_44 :
    m4hi_05a_evBoxOk 2 ⟨303, 305, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_45 :
    m4hi_05a_evBoxOk 2 ⟨305, 307, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_46 :
    m4hi_05a_evBoxOk 2 ⟨307, 309, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_47 :
    m4hi_05a_evBoxOk 2 ⟨309, 311, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_48 :
    m4hi_05a_evBoxOk 2 ⟨311, 313, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_49 :
    m4hi_05a_evBoxOk 2 ⟨313, 315, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_50 :
    m4hi_05a_evBoxOk 2 ⟨315, 317, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_51 :
    m4hi_05a_evBoxOk 2 ⟨317, 319, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_52 :
    m4hi_05a_evBoxOk 2 ⟨319, 321, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_53 :
    m4hi_05a_evBoxOk 2 ⟨321, 323, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_54 :
    m4hi_05a_evBoxOk 2 ⟨323, 327, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_55 :
    m4hi_05a_evBoxOk 2 ⟨327, 331, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_56 :
    m4hi_05a_evBoxOk 2 ⟨331, 335, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_57 :
    m4hi_05a_evBoxOk 2 ⟨335, 339, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_58 :
    m4hi_05a_evBoxOk 2 ⟨339, 343, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_59 :
    m4hi_05a_evBoxOk 2 ⟨343, 347, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_60 :
    m4hi_05a_evBoxOk 2 ⟨347, 351, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_61 :
    m4hi_05a_evBoxOk 2 ⟨351, 355, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_62 :
    m4hi_05a_evBoxOk 2 ⟨355, 359, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_63 :
    m4hi_05a_evBoxOk 2 ⟨359, 363, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_64 :
    m4hi_05a_evBoxOk 2 ⟨363, 367, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_65 :
    m4hi_05a_evBoxOk 2 ⟨367, 371, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_66 :
    m4hi_05a_evBoxOk 2 ⟨371, 375, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_67 :
    m4hi_05a_evBoxOk 2 ⟨375, 379, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_68 :
    m4hi_05a_evBoxOk 2 ⟨379, 383, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_69 :
    m4hi_05a_evBoxOk 2 ⟨383, 387, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_70 :
    m4hi_05a_evBoxOk 2 ⟨387, 391, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_71 :
    m4hi_05a_evBoxOk 2 ⟨391, 395, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_72 :
    m4hi_05a_evBoxOk 2 ⟨395, 399, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_73 :
    m4hi_05a_evBoxOk 2 ⟨399, 403, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_74 :
    m4hi_05a_evBoxOk 2 ⟨403, 407, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_75 :
    m4hi_05a_evBoxOk 2 ⟨407, 411, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_76 :
    m4hi_05a_evBoxOk 2 ⟨411, 415, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_77 :
    m4hi_05a_evBoxOk 2 ⟨415, 419, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_78 :
    m4hi_05a_evBoxOk 2 ⟨419, 423, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_79 :
    m4hi_05a_evBoxOk 2 ⟨423, 427, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_80 :
    m4hi_05a_evBoxOk 2 ⟨427, 431, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_81 :
    m4hi_05a_evBoxOk 2 ⟨431, 435, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_82 :
    m4hi_05a_evBoxOk 2 ⟨435, 439, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_83 :
    m4hi_05a_evBoxOk 2 ⟨439, 443, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_84 :
    m4hi_05a_evBoxOk 2 ⟨443, 447, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_85 :
    m4hi_05a_evBoxOk 2 ⟨447, 451, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_86 :
    m4hi_05a_evBoxOk 2 ⟨451, 455, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_87 :
    m4hi_05a_evBoxOk 2 ⟨455, 459, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_88 :
    m4hi_05a_evBoxOk 2 ⟨459, 463, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_89 :
    m4hi_05a_evBoxOk 2 ⟨463, 467, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_90 :
    m4hi_05a_evBoxOk 2 ⟨467, 471, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_91 :
    m4hi_05a_evBoxOk 2 ⟨471, 475, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_92 :
    m4hi_05a_evBoxOk 2 ⟨475, 479, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_93 :
    m4hi_05a_evBoxOk 2 ⟨479, 483, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_94 :
    m4hi_05a_evBoxOk 2 ⟨483, 487, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_95 :
    m4hi_05a_evBoxOk 2 ⟨487, 491, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_96 :
    m4hi_05a_evBoxOk 2 ⟨491, 495, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_97 :
    m4hi_05a_evBoxOk 2 ⟨495, 499, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_98 :
    m4hi_05a_evBoxOk 2 ⟨499, 507, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_99 :
    m4hi_05a_evBoxOk 2 ⟨507, 515, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_100 :
    m4hi_05a_evBoxOk 2 ⟨515, 523, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_101 :
    m4hi_05a_evBoxOk 2 ⟨523, 531, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_102 :
    m4hi_05a_evBoxOk 2 ⟨531, 539, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_103 :
    m4hi_05a_evBoxOk 2 ⟨539, 547, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_104 :
    m4hi_05a_evBoxOk 2 ⟨547, 555, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_105 :
    m4hi_05a_evBoxOk 2 ⟨555, 563, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_106 :
    m4hi_05a_evBoxOk 2 ⟨563, 571, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_107 :
    m4hi_05a_evBoxOk 2 ⟨571, 579, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_108 :
    m4hi_05a_evBoxOk 2 ⟨579, 587, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_109 :
    m4hi_05a_evBoxOk 2 ⟨587, 595, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_110 :
    m4hi_05a_evBoxOk 2 ⟨595, 603, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_111 :
    m4hi_05a_evBoxOk 2 ⟨603, 611, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_112 :
    m4hi_05a_evBoxOk 2 ⟨611, 619, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_113 :
    m4hi_05a_evBoxOk 2 ⟨619, 635, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_114 :
    m4hi_05a_evBoxOk 2 ⟨635, 651, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_115 :
    m4hi_05a_evBoxOk 2 ⟨651, 667, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_116 :
    m4hi_05a_evBoxOk 2 ⟨667, 683, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_117 :
    m4hi_05a_evBoxOk 2 ⟨683, 699, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_118 :
    m4hi_05a_evBoxOk 2 ⟨699, 715, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_119 :
    m4hi_05a_evBoxOk 2 ⟨715, 731, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_120 :
    m4hi_05a_evBoxOk 2 ⟨731, 747, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_121 :
    m4hi_05a_evBoxOk 2 ⟨747, 763, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_122 :
    m4hi_05a_evBoxOk 2 ⟨763, 779, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_123 :
    m4hi_05a_evBoxOk 2 ⟨779, 795, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_124 :
    m4hi_05a_evBoxOk 2 ⟨795, 811, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_125 :
    m4hi_05a_evBoxOk 2 ⟨811, 827, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_126 :
    m4hi_05a_evBoxOk 2 ⟨827, 843, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_127 :
    m4hi_05a_evBoxOk 2 ⟨843, 875, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_128 :
    m4hi_05a_evBoxOk 2 ⟨875, 907, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_129 :
    m4hi_05a_evBoxOk 2 ⟨907, 939, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_130 :
    m4hi_05a_evBoxOk 2 ⟨939, 971, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_131 :
    m4hi_05a_evBoxOk 2 ⟨971, 1003, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_132 :
    m4hi_05a_evBoxOk 2 ⟨1003, 1035, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_133 :
    m4hi_05a_evBoxOk 2 ⟨1035, 1067, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_134 :
    m4hi_05a_evBoxOk 2 ⟨1067, 1099, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_135 :
    m4hi_05a_evBoxOk 2 ⟨1099, 1131, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_136 :
    m4hi_05a_evBoxOk 2 ⟨1131, 1163, 64, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_137 :
    m4hi_05a_evBoxOk 2 ⟨1163, 1195, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_138 :
    m4hi_05a_evBoxOk 2 ⟨1195, 1227, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_139 :
    m4hi_05a_evBoxOk 2 ⟨1227, 1259, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_140 :
    m4hi_05a_evBoxOk 2 ⟨1259, 1291, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_141 :
    m4hi_05a_evBoxOk 2 ⟨1291, 1323, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_142 :
    m4hi_05a_evBoxOk 2 ⟨1323, 1355, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_143 :
    m4hi_05a_evBoxOk 2 ⟨1355, 1419, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_144 :
    m4hi_05a_evBoxOk 2 ⟨1419, 1483, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_145 :
    m4hi_05a_evBoxOk 2 ⟨1483, 1547, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_146 :
    m4hi_05a_evBoxOk 2 ⟨1547, 1611, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_147 :
    m4hi_05a_evBoxOk 2 ⟨1611, 1675, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_148 :
    m4hi_05a_evBoxOk 2 ⟨1675, 1739, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_149 :
    m4hi_05a_evBoxOk 2 ⟨1739, 1803, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_150 :
    m4hi_05a_evBoxOk 2 ⟨1803, 1867, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_151 :
    m4hi_05a_evBoxOk 2 ⟨1867, 1931, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_152 :
    m4hi_05a_evBoxOk 2 ⟨1931, 1995, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_153 :
    m4hi_05a_evBoxOk 2 ⟨1995, 2059, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_154 :
    m4hi_05a_evBoxOk 2 ⟨2059, 2123, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_155 :
    m4hi_05a_evBoxOk 2 ⟨2123, 2187, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_156 :
    m4hi_05a_evBoxOk 2 ⟨2187, 2251, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_157 :
    m4hi_05a_evBoxOk 2 ⟨2251, 2315, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_158 :
    m4hi_05a_evBoxOk 2 ⟨2315, 2379, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_159 :
    m4hi_05a_evBoxOk 2 ⟨2379, 2443, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_160 :
    m4hi_05a_evBoxOk 2 ⟨2443, 2560, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4hi_05a_ev2_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_05a_m11 m4hi_05a_m12 m4hi_05a_m22
      m4hi_05a_m11Col m4hi_05a_m12Col m4hi_05a_m22Col
      m4hi_05a_hsI m4hi_05a_hσI m4hi_05a_heI
      2 40 1
      347 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_05a_m11 m4hi_05a_m12 m4hi_05a_m22
      m4hi_05a_m11Col m4hi_05a_m12Col m4hi_05a_m22Col
      m4hi_05a_hsI m4hi_05a_hσI m4hi_05a_heI
      2 40 1
      3 1 (m4hi_05a_ev2_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_59 <|
  hr
private theorem m4hi_05a_ev2_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_05a_m11 m4hi_05a_m12 m4hi_05a_m22
      m4hi_05a_m11Col m4hi_05a_m12Col m4hi_05a_m22Col
      m4hi_05a_hsI m4hi_05a_hσI m4hi_05a_heI
      2 40 1
      731 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_05a_m11 m4hi_05a_m12 m4hi_05a_m22
      m4hi_05a_m11Col m4hi_05a_m12Col m4hi_05a_m22Col
      m4hi_05a_hsI m4hi_05a_hσI m4hi_05a_heI
      2 40 1
      347 64 (m4hi_05a_ev2_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_119 <|
  hr
private theorem m4hi_05a_ev2_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_05a_m11 m4hi_05a_m12 m4hi_05a_m22
      m4hi_05a_m11Col m4hi_05a_m12Col m4hi_05a_m22Col
      m4hi_05a_hsI m4hi_05a_hσI m4hi_05a_heI
      2 40 1
      731 64 m4hi_05a_ev2_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_ev2_160 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m4hi_05a_ev2_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_05a_m11 m4hi_05a_m12 m4hi_05a_m22
      m4hi_05a_m11Col m4hi_05a_m12Col m4hi_05a_m22Col
      m4hi_05a_hsI m4hi_05a_hσI m4hi_05a_heI
      2 40 1
      3 1 m4hi_05a_ev2_boxes = true :=
  m4hi_05a_ev2_ok_s0 <|
  m4hi_05a_ev2_ok_s1 <|
  m4hi_05a_ev2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
