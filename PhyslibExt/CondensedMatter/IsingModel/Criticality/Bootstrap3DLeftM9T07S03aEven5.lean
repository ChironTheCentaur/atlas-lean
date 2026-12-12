/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07S03aCore

/-!
# Mixed Even Chunk 5 for `[0.5165,0.51675]x[1.39775,1.398]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `m9t07s_03a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07s_03a_ev10_0 :
    m9t07s_03a_evBoxOk 10 ⟨704, 705, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_1 :
    m9t07s_03a_evBoxOk 10 ⟨705, 706, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_2 :
    m9t07s_03a_evBoxOk 10 ⟨353, 354, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_3 :
    m9t07s_03a_evBoxOk 10 ⟨354, 355, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_4 :
    m9t07s_03a_evBoxOk 10 ⟨355, 356, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_5 :
    m9t07s_03a_evBoxOk 10 ⟨356, 357, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_6 :
    m9t07s_03a_evBoxOk 10 ⟨357, 358, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_7 :
    m9t07s_03a_evBoxOk 10 ⟨358, 359, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_8 :
    m9t07s_03a_evBoxOk 10 ⟨359, 360, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_9 :
    m9t07s_03a_evBoxOk 10 ⟨360, 361, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_10 :
    m9t07s_03a_evBoxOk 10 ⟨361, 362, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_11 :
    m9t07s_03a_evBoxOk 10 ⟨362, 363, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_12 :
    m9t07s_03a_evBoxOk 10 ⟨363, 365, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_13 :
    m9t07s_03a_evBoxOk 10 ⟨365, 367, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_14 :
    m9t07s_03a_evBoxOk 10 ⟨367, 369, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_15 :
    m9t07s_03a_evBoxOk 10 ⟨369, 371, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_16 :
    m9t07s_03a_evBoxOk 10 ⟨371, 373, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_17 :
    m9t07s_03a_evBoxOk 10 ⟨373, 375, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_18 :
    m9t07s_03a_evBoxOk 10 ⟨375, 377, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_19 :
    m9t07s_03a_evBoxOk 10 ⟨377, 379, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_20 :
    m9t07s_03a_evBoxOk 10 ⟨379, 381, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_21 :
    m9t07s_03a_evBoxOk 10 ⟨381, 383, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_22 :
    m9t07s_03a_evBoxOk 10 ⟨383, 385, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_23 :
    m9t07s_03a_evBoxOk 10 ⟨385, 387, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_24 :
    m9t07s_03a_evBoxOk 10 ⟨387, 389, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_25 :
    m9t07s_03a_evBoxOk 10 ⟨389, 391, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_26 :
    m9t07s_03a_evBoxOk 10 ⟨391, 393, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_27 :
    m9t07s_03a_evBoxOk 10 ⟨393, 395, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_28 :
    m9t07s_03a_evBoxOk 10 ⟨395, 397, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_29 :
    m9t07s_03a_evBoxOk 10 ⟨397, 399, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_30 :
    m9t07s_03a_evBoxOk 10 ⟨399, 401, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_31 :
    m9t07s_03a_evBoxOk 10 ⟨401, 403, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_32 :
    m9t07s_03a_evBoxOk 10 ⟨403, 407, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_33 :
    m9t07s_03a_evBoxOk 10 ⟨407, 411, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_34 :
    m9t07s_03a_evBoxOk 10 ⟨411, 415, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_35 :
    m9t07s_03a_evBoxOk 10 ⟨415, 419, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_36 :
    m9t07s_03a_evBoxOk 10 ⟨419, 423, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_37 :
    m9t07s_03a_evBoxOk 10 ⟨423, 427, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_38 :
    m9t07s_03a_evBoxOk 10 ⟨427, 431, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_39 :
    m9t07s_03a_evBoxOk 10 ⟨431, 435, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_40 :
    m9t07s_03a_evBoxOk 10 ⟨435, 439, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_41 :
    m9t07s_03a_evBoxOk 10 ⟨439, 443, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_42 :
    m9t07s_03a_evBoxOk 10 ⟨443, 447, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_43 :
    m9t07s_03a_evBoxOk 10 ⟨447, 451, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_44 :
    m9t07s_03a_evBoxOk 10 ⟨451, 455, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_45 :
    m9t07s_03a_evBoxOk 10 ⟨455, 459, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_46 :
    m9t07s_03a_evBoxOk 10 ⟨459, 463, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_47 :
    m9t07s_03a_evBoxOk 10 ⟨463, 467, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_48 :
    m9t07s_03a_evBoxOk 10 ⟨467, 471, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_49 :
    m9t07s_03a_evBoxOk 10 ⟨471, 475, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_50 :
    m9t07s_03a_evBoxOk 10 ⟨475, 479, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_51 :
    m9t07s_03a_evBoxOk 10 ⟨479, 483, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_52 :
    m9t07s_03a_evBoxOk 10 ⟨483, 487, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_53 :
    m9t07s_03a_evBoxOk 10 ⟨487, 491, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_54 :
    m9t07s_03a_evBoxOk 10 ⟨491, 495, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_55 :
    m9t07s_03a_evBoxOk 10 ⟨495, 499, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_56 :
    m9t07s_03a_evBoxOk 10 ⟨499, 507, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_57 :
    m9t07s_03a_evBoxOk 10 ⟨507, 515, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_58 :
    m9t07s_03a_evBoxOk 10 ⟨515, 523, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_59 :
    m9t07s_03a_evBoxOk 10 ⟨523, 531, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_60 :
    m9t07s_03a_evBoxOk 10 ⟨531, 539, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_61 :
    m9t07s_03a_evBoxOk 10 ⟨539, 547, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_62 :
    m9t07s_03a_evBoxOk 10 ⟨547, 555, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_63 :
    m9t07s_03a_evBoxOk 10 ⟨555, 563, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_64 :
    m9t07s_03a_evBoxOk 10 ⟨563, 571, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_65 :
    m9t07s_03a_evBoxOk 10 ⟨571, 579, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_66 :
    m9t07s_03a_evBoxOk 10 ⟨579, 587, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_67 :
    m9t07s_03a_evBoxOk 10 ⟨587, 595, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_68 :
    m9t07s_03a_evBoxOk 10 ⟨595, 603, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_69 :
    m9t07s_03a_evBoxOk 10 ⟨603, 611, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_70 :
    m9t07s_03a_evBoxOk 10 ⟨611, 619, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_71 :
    m9t07s_03a_evBoxOk 10 ⟨619, 627, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_72 :
    m9t07s_03a_evBoxOk 10 ⟨627, 635, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_73 :
    m9t07s_03a_evBoxOk 10 ⟨635, 643, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_74 :
    m9t07s_03a_evBoxOk 10 ⟨643, 651, 32, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_75 :
    m9t07s_03a_evBoxOk 10 ⟨651, 659, 32, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_76 :
    m9t07s_03a_evBoxOk 10 ⟨659, 667, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_77 :
    m9t07s_03a_evBoxOk 10 ⟨667, 675, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_78 :
    m9t07s_03a_evBoxOk 10 ⟨675, 683, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_79 :
    m9t07s_03a_evBoxOk 10 ⟨683, 691, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_80 :
    m9t07s_03a_evBoxOk 10 ⟨691, 707, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_81 :
    m9t07s_03a_evBoxOk 10 ⟨707, 723, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_82 :
    m9t07s_03a_evBoxOk 10 ⟨723, 739, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_83 :
    m9t07s_03a_evBoxOk 10 ⟨739, 755, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_84 :
    m9t07s_03a_evBoxOk 10 ⟨755, 771, 32, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_85 :
    m9t07s_03a_evBoxOk 10 ⟨771, 787, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_86 :
    m9t07s_03a_evBoxOk 10 ⟨787, 803, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_87 :
    m9t07s_03a_evBoxOk 10 ⟨803, 819, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_88 :
    m9t07s_03a_evBoxOk 10 ⟨819, 835, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_89 :
    m9t07s_03a_evBoxOk 10 ⟨835, 851, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_90 :
    m9t07s_03a_evBoxOk 10 ⟨851, 867, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_91 :
    m9t07s_03a_evBoxOk 10 ⟨867, 883, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_92 :
    m9t07s_03a_evBoxOk 10 ⟨883, 899, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_93 :
    m9t07s_03a_evBoxOk 10 ⟨899, 915, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_94 :
    m9t07s_03a_evBoxOk 10 ⟨915, 931, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_95 :
    m9t07s_03a_evBoxOk 10 ⟨931, 947, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_96 :
    m9t07s_03a_evBoxOk 10 ⟨947, 963, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_97 :
    m9t07s_03a_evBoxOk 10 ⟨963, 979, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_98 :
    m9t07s_03a_evBoxOk 10 ⟨979, 995, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_99 :
    m9t07s_03a_evBoxOk 10 ⟨995, 1027, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_100 :
    m9t07s_03a_evBoxOk 10 ⟨1027, 1059, 32, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_101 :
    m9t07s_03a_evBoxOk 10 ⟨1059, 1091, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_102 :
    m9t07s_03a_evBoxOk 10 ⟨1091, 1123, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_103 :
    m9t07s_03a_evBoxOk 10 ⟨1123, 1155, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_104 :
    m9t07s_03a_evBoxOk 10 ⟨1155, 1187, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_105 :
    m9t07s_03a_evBoxOk 10 ⟨1187, 1219, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_106 :
    m9t07s_03a_evBoxOk 10 ⟨1219, 1251, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_107 :
    m9t07s_03a_evBoxOk 10 ⟨1251, 1283, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_108 :
    m9t07s_03a_evBoxOk 10 ⟨1283, 1315, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_109 :
    m9t07s_03a_evBoxOk 10 ⟨1315, 1347, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_110 :
    m9t07s_03a_evBoxOk 10 ⟨1347, 1379, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_111 :
    m9t07s_03a_evBoxOk 10 ⟨1379, 1411, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_112 :
    m9t07s_03a_evBoxOk 10 ⟨1411, 1443, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_113 :
    m9t07s_03a_evBoxOk 10 ⟨1443, 1475, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_114 :
    m9t07s_03a_evBoxOk 10 ⟨2950, 3011, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_115 :
    m9t07s_03a_evBoxOk 10 ⟨3011, 3072, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_ev10_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03a_m11 m9t07s_03a_m12 m9t07s_03a_m22
      m9t07s_03a_m11Col m9t07s_03a_m12Col m9t07s_03a_m22Col
      m9t07s_03a_hsI m9t07s_03a_hσI m9t07s_03a_heI
      10 48 1
      531 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03a_m11 m9t07s_03a_m12 m9t07s_03a_m22
      m9t07s_03a_m11Col m9t07s_03a_m12Col m9t07s_03a_m22Col
      m9t07s_03a_hsI m9t07s_03a_hσI m9t07s_03a_heI
      10 48 1
      11 1 (m9t07s_03a_ev10_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_59 <|
  hr
private theorem m9t07s_03a_ev10_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03a_m11 m9t07s_03a_m12 m9t07s_03a_m22
      m9t07s_03a_m11Col m9t07s_03a_m12Col m9t07s_03a_m22Col
      m9t07s_03a_hsI m9t07s_03a_hσI m9t07s_03a_heI
      10 48 1
      531 32 m9t07s_03a_ev10_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_ev10_115 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t07s_03a_ev10_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03a_m11 m9t07s_03a_m12 m9t07s_03a_m22
      m9t07s_03a_m11Col m9t07s_03a_m12Col m9t07s_03a_m22Col
      m9t07s_03a_hsI m9t07s_03a_hσI m9t07s_03a_heI
      10 48 1
      11 1 m9t07s_03a_ev10_boxes = true :=
  m9t07s_03a_ev10_ok_s0 <|
  m9t07s_03a_ev10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
