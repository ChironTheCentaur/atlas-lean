/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo32Core

/-!
# Mixed Even Chunk 1 for `[0.508,0.509]x[1.18,1.1875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `m4lo_32` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4lo_32_ev2_0 :
    m4lo_32_evBoxOk 2 ⟨192, 193, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_1 :
    m4lo_32_evBoxOk 2 ⟨193, 195, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_2 :
    m4lo_32_evBoxOk 2 ⟨195, 199, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_3 :
    m4lo_32_evBoxOk 2 ⟨199, 203, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_4 :
    m4lo_32_evBoxOk 2 ⟨203, 207, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_5 :
    m4lo_32_evBoxOk 2 ⟨207, 211, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_6 :
    m4lo_32_evBoxOk 2 ⟨211, 215, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_7 :
    m4lo_32_evBoxOk 2 ⟨215, 219, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_8 :
    m4lo_32_evBoxOk 2 ⟨219, 227, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_9 :
    m4lo_32_evBoxOk 2 ⟨227, 235, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_10 :
    m4lo_32_evBoxOk 2 ⟨235, 243, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_11 :
    m4lo_32_evBoxOk 2 ⟨243, 251, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_12 :
    m4lo_32_evBoxOk 2 ⟨251, 259, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_13 :
    m4lo_32_evBoxOk 2 ⟨259, 263, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_14 :
    m4lo_32_evBoxOk 2 ⟨263, 267, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_15 :
    m4lo_32_evBoxOk 2 ⟨267, 271, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_16 :
    m4lo_32_evBoxOk 2 ⟨271, 275, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_17 :
    m4lo_32_evBoxOk 2 ⟨275, 279, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_18 :
    m4lo_32_evBoxOk 2 ⟨279, 283, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_19 :
    m4lo_32_evBoxOk 2 ⟨283, 287, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_20 :
    m4lo_32_evBoxOk 2 ⟨287, 291, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_21 :
    m4lo_32_evBoxOk 2 ⟨291, 295, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_22 :
    m4lo_32_evBoxOk 2 ⟨295, 299, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_23 :
    m4lo_32_evBoxOk 2 ⟨299, 303, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_24 :
    m4lo_32_evBoxOk 2 ⟨303, 307, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_25 :
    m4lo_32_evBoxOk 2 ⟨307, 311, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_26 :
    m4lo_32_evBoxOk 2 ⟨311, 315, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_27 :
    m4lo_32_evBoxOk 2 ⟨315, 319, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_28 :
    m4lo_32_evBoxOk 2 ⟨319, 323, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_29 :
    m4lo_32_evBoxOk 2 ⟨323, 327, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_30 :
    m4lo_32_evBoxOk 2 ⟨327, 331, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_31 :
    m4lo_32_evBoxOk 2 ⟨331, 335, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_32 :
    m4lo_32_evBoxOk 2 ⟨335, 339, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_33 :
    m4lo_32_evBoxOk 2 ⟨339, 343, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_34 :
    m4lo_32_evBoxOk 2 ⟨343, 347, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_35 :
    m4lo_32_evBoxOk 2 ⟨347, 351, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_36 :
    m4lo_32_evBoxOk 2 ⟨351, 355, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_37 :
    m4lo_32_evBoxOk 2 ⟨355, 359, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_38 :
    m4lo_32_evBoxOk 2 ⟨359, 363, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_39 :
    m4lo_32_evBoxOk 2 ⟨363, 367, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_40 :
    m4lo_32_evBoxOk 2 ⟨367, 371, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_41 :
    m4lo_32_evBoxOk 2 ⟨371, 375, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_42 :
    m4lo_32_evBoxOk 2 ⟨375, 379, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_43 :
    m4lo_32_evBoxOk 2 ⟨379, 383, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_44 :
    m4lo_32_evBoxOk 2 ⟨383, 387, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_45 :
    m4lo_32_evBoxOk 2 ⟨387, 391, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_46 :
    m4lo_32_evBoxOk 2 ⟨391, 395, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_47 :
    m4lo_32_evBoxOk 2 ⟨395, 399, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_48 :
    m4lo_32_evBoxOk 2 ⟨399, 403, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_49 :
    m4lo_32_evBoxOk 2 ⟨403, 407, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_50 :
    m4lo_32_evBoxOk 2 ⟨407, 411, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_51 :
    m4lo_32_evBoxOk 2 ⟨411, 415, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_52 :
    m4lo_32_evBoxOk 2 ⟨415, 419, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_53 :
    m4lo_32_evBoxOk 2 ⟨419, 423, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_54 :
    m4lo_32_evBoxOk 2 ⟨423, 427, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_55 :
    m4lo_32_evBoxOk 2 ⟨427, 431, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_56 :
    m4lo_32_evBoxOk 2 ⟨431, 435, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_57 :
    m4lo_32_evBoxOk 2 ⟨435, 439, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_58 :
    m4lo_32_evBoxOk 2 ⟨439, 443, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_59 :
    m4lo_32_evBoxOk 2 ⟨443, 447, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_60 :
    m4lo_32_evBoxOk 2 ⟨447, 451, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_61 :
    m4lo_32_evBoxOk 2 ⟨451, 459, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_62 :
    m4lo_32_evBoxOk 2 ⟨459, 467, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_63 :
    m4lo_32_evBoxOk 2 ⟨467, 475, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_64 :
    m4lo_32_evBoxOk 2 ⟨475, 483, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_65 :
    m4lo_32_evBoxOk 2 ⟨483, 491, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_66 :
    m4lo_32_evBoxOk 2 ⟨491, 499, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_67 :
    m4lo_32_evBoxOk 2 ⟨499, 507, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_68 :
    m4lo_32_evBoxOk 2 ⟨507, 515, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_69 :
    m4lo_32_evBoxOk 2 ⟨515, 523, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_70 :
    m4lo_32_evBoxOk 2 ⟨523, 531, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_71 :
    m4lo_32_evBoxOk 2 ⟨531, 539, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_72 :
    m4lo_32_evBoxOk 2 ⟨539, 547, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_73 :
    m4lo_32_evBoxOk 2 ⟨547, 555, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_74 :
    m4lo_32_evBoxOk 2 ⟨555, 563, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_75 :
    m4lo_32_evBoxOk 2 ⟨563, 571, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_76 :
    m4lo_32_evBoxOk 2 ⟨571, 579, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_77 :
    m4lo_32_evBoxOk 2 ⟨579, 587, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_78 :
    m4lo_32_evBoxOk 2 ⟨587, 603, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_79 :
    m4lo_32_evBoxOk 2 ⟨603, 619, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_80 :
    m4lo_32_evBoxOk 2 ⟨619, 635, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_81 :
    m4lo_32_evBoxOk 2 ⟨635, 651, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_82 :
    m4lo_32_evBoxOk 2 ⟨651, 667, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_83 :
    m4lo_32_evBoxOk 2 ⟨667, 683, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_84 :
    m4lo_32_evBoxOk 2 ⟨683, 699, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_85 :
    m4lo_32_evBoxOk 2 ⟨699, 715, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_86 :
    m4lo_32_evBoxOk 2 ⟨715, 731, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_87 :
    m4lo_32_evBoxOk 2 ⟨731, 747, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_88 :
    m4lo_32_evBoxOk 2 ⟨747, 763, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_89 :
    m4lo_32_evBoxOk 2 ⟨763, 779, 64, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_90 :
    m4lo_32_evBoxOk 2 ⟨779, 795, 64, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_91 :
    m4lo_32_evBoxOk 2 ⟨795, 811, 64, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_92 :
    m4lo_32_evBoxOk 2 ⟨811, 827, 64, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_93 :
    m4lo_32_evBoxOk 2 ⟨827, 859, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_94 :
    m4lo_32_evBoxOk 2 ⟨859, 891, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_95 :
    m4lo_32_evBoxOk 2 ⟨891, 923, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_96 :
    m4lo_32_evBoxOk 2 ⟨923, 955, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_97 :
    m4lo_32_evBoxOk 2 ⟨955, 987, 64, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_98 :
    m4lo_32_evBoxOk 2 ⟨987, 1019, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_99 :
    m4lo_32_evBoxOk 2 ⟨1019, 1051, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_100 :
    m4lo_32_evBoxOk 2 ⟨1051, 1083, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_101 :
    m4lo_32_evBoxOk 2 ⟨1083, 1115, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_102 :
    m4lo_32_evBoxOk 2 ⟨1115, 1147, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_103 :
    m4lo_32_evBoxOk 2 ⟨1147, 1179, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_104 :
    m4lo_32_evBoxOk 2 ⟨1179, 1211, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_105 :
    m4lo_32_evBoxOk 2 ⟨1211, 1243, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_106 :
    m4lo_32_evBoxOk 2 ⟨1243, 1275, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_107 :
    m4lo_32_evBoxOk 2 ⟨1275, 1307, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_108 :
    m4lo_32_evBoxOk 2 ⟨1307, 1339, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_109 :
    m4lo_32_evBoxOk 2 ⟨1339, 1403, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_110 :
    m4lo_32_evBoxOk 2 ⟨1403, 1467, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_111 :
    m4lo_32_evBoxOk 2 ⟨1467, 1531, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_112 :
    m4lo_32_evBoxOk 2 ⟨1531, 1595, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_113 :
    m4lo_32_evBoxOk 2 ⟨1595, 1659, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_114 :
    m4lo_32_evBoxOk 2 ⟨1659, 1723, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_115 :
    m4lo_32_evBoxOk 2 ⟨1723, 1787, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_116 :
    m4lo_32_evBoxOk 2 ⟨1787, 1851, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_117 :
    m4lo_32_evBoxOk 2 ⟨1851, 1915, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_118 :
    m4lo_32_evBoxOk 2 ⟨1915, 1979, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_119 :
    m4lo_32_evBoxOk 2 ⟨1979, 2043, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_120 :
    m4lo_32_evBoxOk 2 ⟨2043, 2107, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_121 :
    m4lo_32_evBoxOk 2 ⟨2107, 2171, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_122 :
    m4lo_32_evBoxOk 2 ⟨2171, 2235, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_123 :
    m4lo_32_evBoxOk 2 ⟨2235, 2299, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_124 :
    m4lo_32_evBoxOk 2 ⟨2299, 2363, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_125 :
    m4lo_32_evBoxOk 2 ⟨2363, 2427, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_126 :
    m4lo_32_evBoxOk 2 ⟨2427, 2555, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_127 :
    m4lo_32_evBoxOk 2 ⟨2555, 2560, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4lo_32_ev2_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_32_m11 m4lo_32_m12 m4lo_32_m22
      m4lo_32_m11Col m4lo_32_m12Col m4lo_32_m22Col
      m4lo_32_hsI m4lo_32_hσI m4lo_32_heI
      2 40 1
      447 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_32_m11 m4lo_32_m12 m4lo_32_m22
      m4lo_32_m11Col m4lo_32_m12Col m4lo_32_m22Col
      m4lo_32_hsI m4lo_32_hσI m4lo_32_heI
      2 40 1
      3 1 (m4lo_32_ev2_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_59 <|
  hr
private theorem m4lo_32_ev2_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_32_m11 m4lo_32_m12 m4lo_32_m22
      m4lo_32_m11Col m4lo_32_m12Col m4lo_32_m22Col
      m4lo_32_hsI m4lo_32_hσI m4lo_32_heI
      2 40 1
      2043 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_32_m11 m4lo_32_m12 m4lo_32_m22
      m4lo_32_m11Col m4lo_32_m12Col m4lo_32_m22Col
      m4lo_32_hsI m4lo_32_hσI m4lo_32_heI
      2 40 1
      447 64 (m4lo_32_ev2_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_119 <|
  hr
private theorem m4lo_32_ev2_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_32_m11 m4lo_32_m12 m4lo_32_m22
      m4lo_32_m11Col m4lo_32_m12Col m4lo_32_m22Col
      m4lo_32_hsI m4lo_32_hσI m4lo_32_heI
      2 40 1
      2043 64 m4lo_32_ev2_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_32_ev2_127 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m4lo_32_ev2_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_32_m11 m4lo_32_m12 m4lo_32_m22
      m4lo_32_m11Col m4lo_32_m12Col m4lo_32_m22Col
      m4lo_32_hsI m4lo_32_hσI m4lo_32_heI
      2 40 1
      3 1 m4lo_32_ev2_boxes = true :=
  m4lo_32_ev2_ok_s0 <|
  m4lo_32_ev2_ok_s1 <|
  m4lo_32_ev2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
