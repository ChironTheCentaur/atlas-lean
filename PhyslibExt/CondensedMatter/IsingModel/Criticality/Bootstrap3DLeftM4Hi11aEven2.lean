/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi11aCore

/-!
# Mixed Even Chunk 2 for `[0.5085,0.509]x[1.2625,1.26625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m4hi_11a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_11a_ev4_0 :
    m4hi_11a_evBoxOk 4 ⟨320, 321, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_1 :
    m4hi_11a_evBoxOk 4 ⟨321, 323, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_2 :
    m4hi_11a_evBoxOk 4 ⟨323, 327, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_3 :
    m4hi_11a_evBoxOk 4 ⟨327, 331, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_4 :
    m4hi_11a_evBoxOk 4 ⟨331, 335, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_5 :
    m4hi_11a_evBoxOk 4 ⟨335, 339, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_6 :
    m4hi_11a_evBoxOk 4 ⟨339, 343, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_7 :
    m4hi_11a_evBoxOk 4 ⟨343, 347, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_8 :
    m4hi_11a_evBoxOk 4 ⟨347, 351, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_9 :
    m4hi_11a_evBoxOk 4 ⟨351, 355, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_10 :
    m4hi_11a_evBoxOk 4 ⟨355, 359, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_11 :
    m4hi_11a_evBoxOk 4 ⟨359, 363, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_12 :
    m4hi_11a_evBoxOk 4 ⟨363, 367, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_13 :
    m4hi_11a_evBoxOk 4 ⟨367, 371, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_14 :
    m4hi_11a_evBoxOk 4 ⟨371, 375, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_15 :
    m4hi_11a_evBoxOk 4 ⟨375, 379, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_16 :
    m4hi_11a_evBoxOk 4 ⟨379, 383, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_17 :
    m4hi_11a_evBoxOk 4 ⟨383, 387, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_18 :
    m4hi_11a_evBoxOk 4 ⟨387, 391, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_19 :
    m4hi_11a_evBoxOk 4 ⟨391, 395, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_20 :
    m4hi_11a_evBoxOk 4 ⟨395, 399, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_21 :
    m4hi_11a_evBoxOk 4 ⟨399, 403, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_22 :
    m4hi_11a_evBoxOk 4 ⟨403, 407, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_23 :
    m4hi_11a_evBoxOk 4 ⟨407, 411, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_24 :
    m4hi_11a_evBoxOk 4 ⟨411, 415, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_25 :
    m4hi_11a_evBoxOk 4 ⟨415, 419, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_26 :
    m4hi_11a_evBoxOk 4 ⟨419, 423, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_27 :
    m4hi_11a_evBoxOk 4 ⟨423, 427, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_28 :
    m4hi_11a_evBoxOk 4 ⟨427, 431, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_29 :
    m4hi_11a_evBoxOk 4 ⟨431, 435, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_30 :
    m4hi_11a_evBoxOk 4 ⟨435, 439, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_31 :
    m4hi_11a_evBoxOk 4 ⟨439, 443, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_32 :
    m4hi_11a_evBoxOk 4 ⟨443, 447, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_33 :
    m4hi_11a_evBoxOk 4 ⟨447, 451, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_34 :
    m4hi_11a_evBoxOk 4 ⟨451, 455, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_35 :
    m4hi_11a_evBoxOk 4 ⟨455, 459, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_36 :
    m4hi_11a_evBoxOk 4 ⟨459, 463, 64, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_37 :
    m4hi_11a_evBoxOk 4 ⟨463, 465, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_38 :
    m4hi_11a_evBoxOk 4 ⟨465, 467, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_39 :
    m4hi_11a_evBoxOk 4 ⟨467, 469, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_40 :
    m4hi_11a_evBoxOk 4 ⟨469, 471, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_41 :
    m4hi_11a_evBoxOk 4 ⟨471, 473, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_42 :
    m4hi_11a_evBoxOk 4 ⟨473, 475, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_43 :
    m4hi_11a_evBoxOk 4 ⟨475, 477, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_44 :
    m4hi_11a_evBoxOk 4 ⟨477, 479, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_45 :
    m4hi_11a_evBoxOk 4 ⟨479, 481, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_46 :
    m4hi_11a_evBoxOk 4 ⟨481, 483, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_47 :
    m4hi_11a_evBoxOk 4 ⟨483, 485, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_48 :
    m4hi_11a_evBoxOk 4 ⟨485, 487, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_49 :
    m4hi_11a_evBoxOk 4 ⟨487, 489, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_50 :
    m4hi_11a_evBoxOk 4 ⟨489, 491, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_51 :
    m4hi_11a_evBoxOk 4 ⟨491, 493, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_52 :
    m4hi_11a_evBoxOk 4 ⟨493, 495, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_53 :
    m4hi_11a_evBoxOk 4 ⟨495, 497, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_54 :
    m4hi_11a_evBoxOk 4 ⟨497, 499, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_55 :
    m4hi_11a_evBoxOk 4 ⟨499, 501, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_56 :
    m4hi_11a_evBoxOk 4 ⟨501, 503, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_57 :
    m4hi_11a_evBoxOk 4 ⟨503, 507, 64, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_58 :
    m4hi_11a_evBoxOk 4 ⟨507, 511, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_59 :
    m4hi_11a_evBoxOk 4 ⟨511, 515, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_60 :
    m4hi_11a_evBoxOk 4 ⟨515, 519, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_61 :
    m4hi_11a_evBoxOk 4 ⟨519, 523, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_62 :
    m4hi_11a_evBoxOk 4 ⟨523, 527, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_63 :
    m4hi_11a_evBoxOk 4 ⟨527, 531, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_64 :
    m4hi_11a_evBoxOk 4 ⟨531, 535, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_65 :
    m4hi_11a_evBoxOk 4 ⟨535, 539, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_66 :
    m4hi_11a_evBoxOk 4 ⟨539, 543, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_67 :
    m4hi_11a_evBoxOk 4 ⟨543, 547, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_68 :
    m4hi_11a_evBoxOk 4 ⟨547, 555, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_69 :
    m4hi_11a_evBoxOk 4 ⟨555, 563, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_70 :
    m4hi_11a_evBoxOk 4 ⟨563, 571, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_71 :
    m4hi_11a_evBoxOk 4 ⟨571, 579, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_72 :
    m4hi_11a_evBoxOk 4 ⟨579, 587, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_73 :
    m4hi_11a_evBoxOk 4 ⟨587, 595, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_74 :
    m4hi_11a_evBoxOk 4 ⟨595, 603, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_75 :
    m4hi_11a_evBoxOk 4 ⟨603, 611, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_76 :
    m4hi_11a_evBoxOk 4 ⟨611, 619, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_77 :
    m4hi_11a_evBoxOk 4 ⟨619, 627, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_78 :
    m4hi_11a_evBoxOk 4 ⟨627, 635, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_79 :
    m4hi_11a_evBoxOk 4 ⟨635, 643, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_80 :
    m4hi_11a_evBoxOk 4 ⟨643, 659, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_81 :
    m4hi_11a_evBoxOk 4 ⟨659, 675, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_82 :
    m4hi_11a_evBoxOk 4 ⟨675, 691, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_83 :
    m4hi_11a_evBoxOk 4 ⟨691, 707, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_84 :
    m4hi_11a_evBoxOk 4 ⟨707, 723, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_85 :
    m4hi_11a_evBoxOk 4 ⟨723, 739, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_86 :
    m4hi_11a_evBoxOk 4 ⟨739, 755, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_87 :
    m4hi_11a_evBoxOk 4 ⟨755, 771, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_88 :
    m4hi_11a_evBoxOk 4 ⟨771, 787, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_89 :
    m4hi_11a_evBoxOk 4 ⟨787, 803, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_90 :
    m4hi_11a_evBoxOk 4 ⟨803, 819, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_91 :
    m4hi_11a_evBoxOk 4 ⟨819, 835, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_92 :
    m4hi_11a_evBoxOk 4 ⟨835, 851, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_93 :
    m4hi_11a_evBoxOk 4 ⟨851, 883, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_94 :
    m4hi_11a_evBoxOk 4 ⟨883, 915, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_95 :
    m4hi_11a_evBoxOk 4 ⟨915, 947, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_96 :
    m4hi_11a_evBoxOk 4 ⟨947, 979, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_97 :
    m4hi_11a_evBoxOk 4 ⟨979, 1011, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_98 :
    m4hi_11a_evBoxOk 4 ⟨1011, 1043, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_99 :
    m4hi_11a_evBoxOk 4 ⟨1043, 1075, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_100 :
    m4hi_11a_evBoxOk 4 ⟨1075, 1107, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_101 :
    m4hi_11a_evBoxOk 4 ⟨1107, 1139, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_102 :
    m4hi_11a_evBoxOk 4 ⟨1139, 1171, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_103 :
    m4hi_11a_evBoxOk 4 ⟨1171, 1203, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_104 :
    m4hi_11a_evBoxOk 4 ⟨1203, 1235, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_105 :
    m4hi_11a_evBoxOk 4 ⟨1235, 1267, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_106 :
    m4hi_11a_evBoxOk 4 ⟨1267, 1299, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_107 :
    m4hi_11a_evBoxOk 4 ⟨1299, 1331, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_108 :
    m4hi_11a_evBoxOk 4 ⟨1331, 1395, 64, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_109 :
    m4hi_11a_evBoxOk 4 ⟨1395, 1459, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_110 :
    m4hi_11a_evBoxOk 4 ⟨1459, 1523, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_111 :
    m4hi_11a_evBoxOk 4 ⟨1523, 1587, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_112 :
    m4hi_11a_evBoxOk 4 ⟨1587, 1651, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_113 :
    m4hi_11a_evBoxOk 4 ⟨1651, 1715, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_114 :
    m4hi_11a_evBoxOk 4 ⟨1715, 1779, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_115 :
    m4hi_11a_evBoxOk 4 ⟨1779, 1843, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_116 :
    m4hi_11a_evBoxOk 4 ⟨1843, 1907, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_117 :
    m4hi_11a_evBoxOk 4 ⟨1907, 1971, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_118 :
    m4hi_11a_evBoxOk 4 ⟨1971, 2035, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_119 :
    m4hi_11a_evBoxOk 4 ⟨2035, 2099, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_120 :
    m4hi_11a_evBoxOk 4 ⟨2099, 2163, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_121 :
    m4hi_11a_evBoxOk 4 ⟨2163, 2227, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_122 :
    m4hi_11a_evBoxOk 4 ⟨2227, 2291, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_123 :
    m4hi_11a_evBoxOk 4 ⟨2291, 2355, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_124 :
    m4hi_11a_evBoxOk 4 ⟨2355, 2419, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_125 :
    m4hi_11a_evBoxOk 4 ⟨2419, 2547, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_126 :
    m4hi_11a_evBoxOk 4 ⟨2547, 2560, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11a_m11 m4hi_11a_m12 m4hi_11a_m22
      m4hi_11a_m11Col m4hi_11a_m12Col m4hi_11a_m22Col
      m4hi_11a_hsI m4hi_11a_hσI m4hi_11a_heI
      4 40 1
      515 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11a_m11 m4hi_11a_m12 m4hi_11a_m22
      m4hi_11a_m11Col m4hi_11a_m12Col m4hi_11a_m22Col
      m4hi_11a_hsI m4hi_11a_hσI m4hi_11a_heI
      4 40 1
      5 1 (m4hi_11a_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_59 <|
  hr
private theorem m4hi_11a_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11a_m11 m4hi_11a_m12 m4hi_11a_m22
      m4hi_11a_m11Col m4hi_11a_m12Col m4hi_11a_m22Col
      m4hi_11a_hsI m4hi_11a_hσI m4hi_11a_heI
      4 40 1
      2099 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11a_m11 m4hi_11a_m12 m4hi_11a_m22
      m4hi_11a_m11Col m4hi_11a_m12Col m4hi_11a_m22Col
      m4hi_11a_hsI m4hi_11a_hσI m4hi_11a_heI
      4 40 1
      515 64 (m4hi_11a_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_119 <|
  hr
private theorem m4hi_11a_ev4_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11a_m11 m4hi_11a_m12 m4hi_11a_m22
      m4hi_11a_m11Col m4hi_11a_m12Col m4hi_11a_m22Col
      m4hi_11a_hsI m4hi_11a_hσI m4hi_11a_heI
      4 40 1
      2099 64 m4hi_11a_ev4_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev4_126 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m4hi_11a_ev4_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11a_m11 m4hi_11a_m12 m4hi_11a_m22
      m4hi_11a_m11Col m4hi_11a_m12Col m4hi_11a_m22Col
      m4hi_11a_hsI m4hi_11a_hσI m4hi_11a_heI
      4 40 1
      5 1 m4hi_11a_ev4_boxes = true :=
  m4hi_11a_ev4_ok_s0 <|
  m4hi_11a_ev4_ok_s1 <|
  m4hi_11a_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
