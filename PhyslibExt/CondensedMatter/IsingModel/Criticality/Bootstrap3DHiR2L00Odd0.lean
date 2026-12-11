/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR2L00Core

/-!
# Mixed Odd Chunk 0 for `[0.51425,0.5145]x[1.3695,1.37075]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..0]` for `hr2l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr2l_00_od0_0 :
    hr2l_00_odBoxOk 0
      ⟨24, 25, 8, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_1 :
    hr2l_00_odBoxOk 0
      ⟨25, 26, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_2 :
    hr2l_00_odBoxOk 0
      ⟨26, 27, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_3 :
    hr2l_00_odBoxOk 0
      ⟨27, 28, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_4 :
    hr2l_00_odBoxOk 0
      ⟨28, 29, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_5 :
    hr2l_00_odBoxOk 0
      ⟨29, 30, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_6 :
    hr2l_00_odBoxOk 0
      ⟨30, 31, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_7 :
    hr2l_00_odBoxOk 0
      ⟨31, 32, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_8 :
    hr2l_00_odBoxOk 0
      ⟨32, 33, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_9 :
    hr2l_00_odBoxOk 0
      ⟨33, 34, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_10 :
    hr2l_00_odBoxOk 0
      ⟨34, 35, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_11 :
    hr2l_00_odBoxOk 0
      ⟨35, 36, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_12 :
    hr2l_00_odBoxOk 0
      ⟨36, 37, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_13 :
    hr2l_00_odBoxOk 0
      ⟨37, 38, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_14 :
    hr2l_00_odBoxOk 0
      ⟨38, 39, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_15 :
    hr2l_00_odBoxOk 0
      ⟨39, 40, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_16 :
    hr2l_00_odBoxOk 0
      ⟨40, 41, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_17 :
    hr2l_00_odBoxOk 0
      ⟨41, 42, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_18 :
    hr2l_00_odBoxOk 0
      ⟨42, 43, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_19 :
    hr2l_00_odBoxOk 0
      ⟨43, 44, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_20 :
    hr2l_00_odBoxOk 0
      ⟨44, 45, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_21 :
    hr2l_00_odBoxOk 0
      ⟨45, 46, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_22 :
    hr2l_00_odBoxOk 0
      ⟨46, 47, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_23 :
    hr2l_00_odBoxOk 0
      ⟨47, 48, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_24 :
    hr2l_00_odBoxOk 0
      ⟨48, 49, 8, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_25 :
    hr2l_00_odBoxOk 0
      ⟨49, 50, 8, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_26 :
    hr2l_00_odBoxOk 0
      ⟨100, 101, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_27 :
    hr2l_00_odBoxOk 0
      ⟨101, 102, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_28 :
    hr2l_00_odBoxOk 0
      ⟨102, 103, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_29 :
    hr2l_00_odBoxOk 0
      ⟨103, 104, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_30 :
    hr2l_00_odBoxOk 0
      ⟨104, 105, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_31 :
    hr2l_00_odBoxOk 0
      ⟨105, 106, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_32 :
    hr2l_00_odBoxOk 0
      ⟨106, 107, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_33 :
    hr2l_00_odBoxOk 0
      ⟨107, 108, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_34 :
    hr2l_00_odBoxOk 0
      ⟨108, 109, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_35 :
    hr2l_00_odBoxOk 0
      ⟨218, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_36 :
    hr2l_00_odBoxOk 0
      ⟨219, 220, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_37 :
    hr2l_00_odBoxOk 0
      ⟨220, 221, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_38 :
    hr2l_00_odBoxOk 0
      ⟨221, 222, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_39 :
    hr2l_00_odBoxOk 0
      ⟨222, 223, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_40 :
    hr2l_00_odBoxOk 0
      ⟨223, 224, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_41 :
    hr2l_00_odBoxOk 0
      ⟨224, 225, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_42 :
    hr2l_00_odBoxOk 0
      ⟨450, 451, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_43 :
    hr2l_00_odBoxOk 0
      ⟨451, 452, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_44 :
    hr2l_00_odBoxOk 0
      ⟨452, 453, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_45 :
    hr2l_00_odBoxOk 0
      ⟨453, 454, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_46 :
    hr2l_00_odBoxOk 0
      ⟨454, 455, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_47 :
    hr2l_00_odBoxOk 0
      ⟨455, 456, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_48 :
    hr2l_00_odBoxOk 0
      ⟨456, 457, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_49 :
    hr2l_00_odBoxOk 0
      ⟨457, 458, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_50 :
    hr2l_00_odBoxOk 0
      ⟨458, 459, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_51 :
    hr2l_00_odBoxOk 0
      ⟨459, 460, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_52 :
    hr2l_00_odBoxOk 0
      ⟨230, 231, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_53 :
    hr2l_00_odBoxOk 0
      ⟨231, 232, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_54 :
    hr2l_00_odBoxOk 0
      ⟨232, 233, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_55 :
    hr2l_00_odBoxOk 0
      ⟨233, 234, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_56 :
    hr2l_00_odBoxOk 0
      ⟨234, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_57 :
    hr2l_00_odBoxOk 0
      ⟨235, 236, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_58 :
    hr2l_00_odBoxOk 0
      ⟨236, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_59 :
    hr2l_00_odBoxOk 0
      ⟨237, 239, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_60 :
    hr2l_00_odBoxOk 0
      ⟨239, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_61 :
    hr2l_00_odBoxOk 0
      ⟨241, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_62 :
    hr2l_00_odBoxOk 0
      ⟨243, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_63 :
    hr2l_00_odBoxOk 0
      ⟨245, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_64 :
    hr2l_00_odBoxOk 0
      ⟨247, 249, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_65 :
    hr2l_00_odBoxOk 0
      ⟨249, 251, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_66 :
    hr2l_00_odBoxOk 0
      ⟨251, 253, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_67 :
    hr2l_00_odBoxOk 0
      ⟨253, 257, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_68 :
    hr2l_00_odBoxOk 0
      ⟨257, 261, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_69 :
    hr2l_00_odBoxOk 0
      ⟨261, 265, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_70 :
    hr2l_00_odBoxOk 0
      ⟨265, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_71 :
    hr2l_00_odBoxOk 0
      ⟨269, 273, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_72 :
    hr2l_00_odBoxOk 0
      ⟨273, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_73 :
    hr2l_00_odBoxOk 0
      ⟨277, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_74 :
    hr2l_00_odBoxOk 0
      ⟨281, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_75 :
    hr2l_00_odBoxOk 0
      ⟨285, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_76 :
    hr2l_00_odBoxOk 0
      ⟨289, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_77 :
    hr2l_00_odBoxOk 0
      ⟨293, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_78 :
    hr2l_00_odBoxOk 0
      ⟨297, 305, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_79 :
    hr2l_00_odBoxOk 0
      ⟨305, 313, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_80 :
    hr2l_00_odBoxOk 0
      ⟨313, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_81 :
    hr2l_00_odBoxOk 0
      ⟨321, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_82 :
    hr2l_00_odBoxOk 0
      ⟨329, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_83 :
    hr2l_00_odBoxOk 0
      ⟨337, 345, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_84 :
    hr2l_00_odBoxOk 0
      ⟨345, 353, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_85 :
    hr2l_00_odBoxOk 0
      ⟨353, 361, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_86 :
    hr2l_00_odBoxOk 0
      ⟨361, 369, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_87 :
    hr2l_00_odBoxOk 0
      ⟨369, 377, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_88 :
    hr2l_00_odBoxOk 0
      ⟨377, 385, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_89 :
    hr2l_00_odBoxOk 0
      ⟨385, 393, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_90 :
    hr2l_00_odBoxOk 0
      ⟨393, 409, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_91 :
    hr2l_00_odBoxOk 0
      ⟨409, 425, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_92 :
    hr2l_00_odBoxOk 0
      ⟨425, 441, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_93 :
    hr2l_00_odBoxOk 0
      ⟨441, 457, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_94 :
    hr2l_00_odBoxOk 0
      ⟨457, 473, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_95 :
    hr2l_00_odBoxOk 0
      ⟨473, 489, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_96 :
    hr2l_00_odBoxOk 0
      ⟨489, 505, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_97 :
    hr2l_00_odBoxOk 0
      ⟨505, 521, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_98 :
    hr2l_00_odBoxOk 0
      ⟨521, 537, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_99 :
    hr2l_00_odBoxOk 0
      ⟨537, 553, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_100 :
    hr2l_00_odBoxOk 0
      ⟨553, 569, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_101 :
    hr2l_00_odBoxOk 0
      ⟨569, 601, 32, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_102 :
    hr2l_00_odBoxOk 0
      ⟨601, 633, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_103 :
    hr2l_00_odBoxOk 0
      ⟨633, 665, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_104 :
    hr2l_00_odBoxOk 0
      ⟨665, 697, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_105 :
    hr2l_00_odBoxOk 0
      ⟨697, 729, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_106 :
    hr2l_00_odBoxOk 0
      ⟨729, 761, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_107 :
    hr2l_00_odBoxOk 0
      ⟨761, 793, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_108 :
    hr2l_00_odBoxOk 0
      ⟨793, 825, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_109 :
    hr2l_00_odBoxOk 0
      ⟨825, 857, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_110 :
    hr2l_00_odBoxOk 0
      ⟨857, 889, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_111 :
    hr2l_00_odBoxOk 0
      ⟨889, 953, 32, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_112 :
    hr2l_00_odBoxOk 0
      ⟨953, 1017, 32, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_113 :
    hr2l_00_odBoxOk 0
      ⟨1017, 1081, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_114 :
    hr2l_00_odBoxOk 0
      ⟨1081, 1145, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_115 :
    hr2l_00_odBoxOk 0
      ⟨1145, 1209, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_116 :
    hr2l_00_odBoxOk 0
      ⟨1209, 1273, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_117 :
    hr2l_00_odBoxOk 0
      ⟨1273, 1337, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_118 :
    hr2l_00_odBoxOk 0
      ⟨1337, 1401, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_119 :
    hr2l_00_odBoxOk 0
      ⟨1401, 1465, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_120 :
    hr2l_00_odBoxOk 0
      ⟨1465, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 0
      48 1
      239 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 0
      48 1
      3 1 (hr2l_00_od0_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_59 <|
  hr
private theorem hr2l_00_od0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 0
      48 1
      1465 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 0
      48 1
      239 32 (hr2l_00_od0_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_119 <|
  hr
private theorem hr2l_00_od0_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 0
      48 1
      1465 32 hr2l_00_od0_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od0_120 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem hr2l_00_od0_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 0
      48 1
      3 1 hr2l_00_od0_boxes = true :=
  hr2l_00_od0_ok_s0 <|
  hr2l_00_od0_ok_s1 <|
  hr2l_00_od0_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
