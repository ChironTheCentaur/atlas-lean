/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A31bbbCore

/-!
# Mixed Odd Chunk 2 for `[0.5165,0.517]x[1.27875,1.28]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m8a_31bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_31bbb_od2_0 :
    m8a_31bbb_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_1 :
    m8a_31bbb_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_2 :
    m8a_31bbb_odBoxOk 2
      ⟨50, 51, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_3 :
    m8a_31bbb_odBoxOk 2
      ⟨102, 103, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_4 :
    m8a_31bbb_odBoxOk 2
      ⟨103, 104, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_5 :
    m8a_31bbb_odBoxOk 2
      ⟨104, 105, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_6 :
    m8a_31bbb_odBoxOk 2
      ⟨105, 106, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_7 :
    m8a_31bbb_odBoxOk 2
      ⟨106, 107, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_8 :
    m8a_31bbb_odBoxOk 2
      ⟨107, 108, 32, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_9 :
    m8a_31bbb_odBoxOk 2
      ⟨108, 109, 32, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_10 :
    m8a_31bbb_odBoxOk 2
      ⟨109, 110, 32, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_11 :
    m8a_31bbb_odBoxOk 2
      ⟨110, 111, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_12 :
    m8a_31bbb_odBoxOk 2
      ⟨111, 112, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_13 :
    m8a_31bbb_odBoxOk 2
      ⟨224, 225, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_14 :
    m8a_31bbb_odBoxOk 2
      ⟨225, 226, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_15 :
    m8a_31bbb_odBoxOk 2
      ⟨226, 227, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_16 :
    m8a_31bbb_odBoxOk 2
      ⟨227, 229, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_17 :
    m8a_31bbb_odBoxOk 2
      ⟨229, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_18 :
    m8a_31bbb_odBoxOk 2
      ⟨231, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_19 :
    m8a_31bbb_odBoxOk 2
      ⟨233, 235, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_20 :
    m8a_31bbb_odBoxOk 2
      ⟨235, 237, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_21 :
    m8a_31bbb_odBoxOk 2
      ⟨237, 239, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_22 :
    m8a_31bbb_odBoxOk 2
      ⟨239, 241, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_23 :
    m8a_31bbb_odBoxOk 2
      ⟨241, 243, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_24 :
    m8a_31bbb_odBoxOk 2
      ⟨243, 245, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_25 :
    m8a_31bbb_odBoxOk 2
      ⟨245, 249, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_26 :
    m8a_31bbb_odBoxOk 2
      ⟨249, 253, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_27 :
    m8a_31bbb_odBoxOk 2
      ⟨253, 257, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_28 :
    m8a_31bbb_odBoxOk 2
      ⟨257, 261, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_29 :
    m8a_31bbb_odBoxOk 2
      ⟨261, 265, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_30 :
    m8a_31bbb_odBoxOk 2
      ⟨265, 269, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_31 :
    m8a_31bbb_odBoxOk 2
      ⟨269, 273, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_32 :
    m8a_31bbb_odBoxOk 2
      ⟨273, 277, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_33 :
    m8a_31bbb_odBoxOk 2
      ⟨277, 281, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_34 :
    m8a_31bbb_odBoxOk 2
      ⟨281, 285, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_35 :
    m8a_31bbb_odBoxOk 2
      ⟨285, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_36 :
    m8a_31bbb_odBoxOk 2
      ⟨289, 291, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_37 :
    m8a_31bbb_odBoxOk 2
      ⟨291, 293, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_38 :
    m8a_31bbb_odBoxOk 2
      ⟨293, 295, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_39 :
    m8a_31bbb_odBoxOk 2
      ⟨295, 297, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_40 :
    m8a_31bbb_odBoxOk 2
      ⟨297, 299, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_41 :
    m8a_31bbb_odBoxOk 2
      ⟨299, 301, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_42 :
    m8a_31bbb_odBoxOk 2
      ⟨301, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_43 :
    m8a_31bbb_odBoxOk 2
      ⟨303, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_44 :
    m8a_31bbb_odBoxOk 2
      ⟨305, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_45 :
    m8a_31bbb_odBoxOk 2
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_46 :
    m8a_31bbb_odBoxOk 2
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_47 :
    m8a_31bbb_odBoxOk 2
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_48 :
    m8a_31bbb_odBoxOk 2
      ⟨310, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_49 :
    m8a_31bbb_odBoxOk 2
      ⟨311, 312, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_50 :
    m8a_31bbb_odBoxOk 2
      ⟨312, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_51 :
    m8a_31bbb_odBoxOk 2
      ⟨313, 314, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_52 :
    m8a_31bbb_odBoxOk 2
      ⟨314, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_53 :
    m8a_31bbb_odBoxOk 2
      ⟨315, 316, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_54 :
    m8a_31bbb_odBoxOk 2
      ⟨316, 317, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_55 :
    m8a_31bbb_odBoxOk 2
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_56 :
    m8a_31bbb_odBoxOk 2
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_57 :
    m8a_31bbb_odBoxOk 2
      ⟨319, 321, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_58 :
    m8a_31bbb_odBoxOk 2
      ⟨321, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_59 :
    m8a_31bbb_odBoxOk 2
      ⟨323, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_60 :
    m8a_31bbb_odBoxOk 2
      ⟨325, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_61 :
    m8a_31bbb_odBoxOk 2
      ⟨327, 329, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_62 :
    m8a_31bbb_odBoxOk 2
      ⟨329, 331, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_63 :
    m8a_31bbb_odBoxOk 2
      ⟨331, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_64 :
    m8a_31bbb_odBoxOk 2
      ⟨335, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_65 :
    m8a_31bbb_odBoxOk 2
      ⟨339, 343, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_66 :
    m8a_31bbb_odBoxOk 2
      ⟨343, 347, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_67 :
    m8a_31bbb_odBoxOk 2
      ⟨347, 351, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_68 :
    m8a_31bbb_odBoxOk 2
      ⟨351, 355, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_69 :
    m8a_31bbb_odBoxOk 2
      ⟨355, 359, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_70 :
    m8a_31bbb_odBoxOk 2
      ⟨359, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_71 :
    m8a_31bbb_odBoxOk 2
      ⟨367, 375, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_72 :
    m8a_31bbb_odBoxOk 2
      ⟨375, 383, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_73 :
    m8a_31bbb_odBoxOk 2
      ⟨383, 391, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_74 :
    m8a_31bbb_odBoxOk 2
      ⟨391, 399, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_75 :
    m8a_31bbb_odBoxOk 2
      ⟨399, 407, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_76 :
    m8a_31bbb_odBoxOk 2
      ⟨407, 415, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_77 :
    m8a_31bbb_odBoxOk 2
      ⟨415, 423, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_78 :
    m8a_31bbb_odBoxOk 2
      ⟨423, 439, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_79 :
    m8a_31bbb_odBoxOk 2
      ⟨439, 455, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_80 :
    m8a_31bbb_odBoxOk 2
      ⟨455, 471, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_81 :
    m8a_31bbb_odBoxOk 2
      ⟨471, 487, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_82 :
    m8a_31bbb_odBoxOk 2
      ⟨487, 503, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_83 :
    m8a_31bbb_odBoxOk 2
      ⟨503, 519, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_84 :
    m8a_31bbb_odBoxOk 2
      ⟨519, 535, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_85 :
    m8a_31bbb_odBoxOk 2
      ⟨535, 551, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_86 :
    m8a_31bbb_odBoxOk 2
      ⟨551, 567, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_87 :
    m8a_31bbb_odBoxOk 2
      ⟨567, 599, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_88 :
    m8a_31bbb_odBoxOk 2
      ⟨599, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_89 :
    m8a_31bbb_odBoxOk 2
      ⟨631, 663, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_90 :
    m8a_31bbb_odBoxOk 2
      ⟨663, 695, 64, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_91 :
    m8a_31bbb_odBoxOk 2
      ⟨695, 727, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_92 :
    m8a_31bbb_odBoxOk 2
      ⟨727, 759, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_93 :
    m8a_31bbb_odBoxOk 2
      ⟨759, 791, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_94 :
    m8a_31bbb_odBoxOk 2
      ⟨791, 823, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_95 :
    m8a_31bbb_odBoxOk 2
      ⟨823, 887, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_96 :
    m8a_31bbb_odBoxOk 2
      ⟨887, 951, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_97 :
    m8a_31bbb_odBoxOk 2
      ⟨951, 1015, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_98 :
    m8a_31bbb_odBoxOk 2
      ⟨1015, 1079, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_99 :
    m8a_31bbb_odBoxOk 2
      ⟨1079, 1143, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_100 :
    m8a_31bbb_odBoxOk 2
      ⟨1143, 1207, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_101 :
    m8a_31bbb_odBoxOk 2
      ⟨1207, 1271, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_102 :
    m8a_31bbb_odBoxOk 2
      ⟨1271, 1335, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_103 :
    m8a_31bbb_odBoxOk 2
      ⟨1335, 1463, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_104 :
    m8a_31bbb_odBoxOk 2
      ⟨1463, 1591, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_105 :
    m8a_31bbb_odBoxOk 2
      ⟨1591, 1719, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_106 :
    m8a_31bbb_odBoxOk 2
      ⟨1719, 1847, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_107 :
    m8a_31bbb_odBoxOk 2
      ⟨1847, 1975, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_108 :
    m8a_31bbb_odBoxOk 2
      ⟨1975, 2103, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_109 :
    m8a_31bbb_odBoxOk 2
      ⟨2103, 2231, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_110 :
    m8a_31bbb_odBoxOk 2
      ⟨2231, 2487, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_111 :
    m8a_31bbb_odBoxOk 2
      ⟨2487, 2743, 64, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_112 :
    m8a_31bbb_odBoxOk 2
      ⟨2743, 2999, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_113 :
    m8a_31bbb_odBoxOk 2
      ⟨2999, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bbb_pPos m8a_31bbb_pNeg m8a_31bbb_pPosCol m8a_31bbb_pNegCol
      2066 2068 5115 5120 4000 2
      48 1
      325 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bbb_pPos m8a_31bbb_pNeg m8a_31bbb_pPosCol m8a_31bbb_pNegCol
      2066 2068 5115 5120 4000 2
      48 1
      3 1 (m8a_31bbb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_59 <|
  hr
private theorem m8a_31bbb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bbb_pPos m8a_31bbb_pNeg m8a_31bbb_pPosCol m8a_31bbb_pNegCol
      2066 2068 5115 5120 4000 2
      48 1
      325 64 m8a_31bbb_od2_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od2_113 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8a_31bbb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bbb_pPos m8a_31bbb_pNeg m8a_31bbb_pPosCol m8a_31bbb_pNegCol
      2066 2068 5115 5120 4000 2
      48 1
      3 1 m8a_31bbb_od2_boxes = true :=
  m8a_31bbb_od2_ok_s0 <|
  m8a_31bbb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
