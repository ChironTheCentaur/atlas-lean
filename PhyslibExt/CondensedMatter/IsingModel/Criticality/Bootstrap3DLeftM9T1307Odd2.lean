/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1307Core

/-!
# Mixed Odd Chunk 2 for `[0.516,0.517]x[1.4095,1.41]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9t13_07` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t13_07_od2_0 :
    m9t13_07_odBoxOk 2
      ⟨48, 49, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_1 :
    m9t13_07_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_2 :
    m9t13_07_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_3 :
    m9t13_07_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_4 :
    m9t13_07_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_5 :
    m9t13_07_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_6 :
    m9t13_07_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_7 :
    m9t13_07_odBoxOk 2
      ⟨55, 56, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_8 :
    m9t13_07_odBoxOk 2
      ⟨112, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_9 :
    m9t13_07_odBoxOk 2
      ⟨113, 114, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_10 :
    m9t13_07_odBoxOk 2
      ⟨114, 115, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_11 :
    m9t13_07_odBoxOk 2
      ⟨115, 116, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_12 :
    m9t13_07_odBoxOk 2
      ⟨116, 117, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_13 :
    m9t13_07_odBoxOk 2
      ⟨117, 118, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_14 :
    m9t13_07_odBoxOk 2
      ⟨118, 119, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_15 :
    m9t13_07_odBoxOk 2
      ⟨119, 120, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_16 :
    m9t13_07_odBoxOk 2
      ⟨120, 121, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_17 :
    m9t13_07_odBoxOk 2
      ⟨121, 122, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_18 :
    m9t13_07_odBoxOk 2
      ⟨122, 123, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_19 :
    m9t13_07_odBoxOk 2
      ⟨123, 124, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_20 :
    m9t13_07_odBoxOk 2
      ⟨124, 125, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_21 :
    m9t13_07_odBoxOk 2
      ⟨125, 126, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_22 :
    m9t13_07_odBoxOk 2
      ⟨126, 127, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_23 :
    m9t13_07_odBoxOk 2
      ⟨127, 128, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_24 :
    m9t13_07_odBoxOk 2
      ⟨128, 129, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_25 :
    m9t13_07_odBoxOk 2
      ⟨258, 259, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_26 :
    m9t13_07_odBoxOk 2
      ⟨259, 260, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_27 :
    m9t13_07_odBoxOk 2
      ⟨260, 261, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_28 :
    m9t13_07_odBoxOk 2
      ⟨261, 262, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_29 :
    m9t13_07_odBoxOk 2
      ⟨262, 263, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_30 :
    m9t13_07_odBoxOk 2
      ⟨263, 264, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_31 :
    m9t13_07_odBoxOk 2
      ⟨264, 265, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_32 :
    m9t13_07_odBoxOk 2
      ⟨265, 266, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_33 :
    m9t13_07_odBoxOk 2
      ⟨266, 267, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_34 :
    m9t13_07_odBoxOk 2
      ⟨534, 535, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_35 :
    m9t13_07_odBoxOk 2
      ⟨535, 536, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_36 :
    m9t13_07_odBoxOk 2
      ⟨536, 537, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_37 :
    m9t13_07_odBoxOk 2
      ⟨537, 538, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_38 :
    m9t13_07_odBoxOk 2
      ⟨538, 539, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_39 :
    m9t13_07_odBoxOk 2
      ⟨539, 540, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_40 :
    m9t13_07_odBoxOk 2
      ⟨540, 541, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_41 :
    m9t13_07_odBoxOk 2
      ⟨541, 542, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_42 :
    m9t13_07_odBoxOk 2
      ⟨542, 543, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_43 :
    m9t13_07_odBoxOk 2
      ⟨543, 544, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_44 :
    m9t13_07_odBoxOk 2
      ⟨544, 545, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_45 :
    m9t13_07_odBoxOk 2
      ⟨545, 546, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_46 :
    m9t13_07_odBoxOk 2
      ⟨546, 547, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_47 :
    m9t13_07_odBoxOk 2
      ⟨547, 548, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_48 :
    m9t13_07_odBoxOk 2
      ⟨274, 275, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_49 :
    m9t13_07_odBoxOk 2
      ⟨275, 276, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_50 :
    m9t13_07_odBoxOk 2
      ⟨276, 277, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_51 :
    m9t13_07_odBoxOk 2
      ⟨277, 278, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_52 :
    m9t13_07_odBoxOk 2
      ⟨278, 279, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_53 :
    m9t13_07_odBoxOk 2
      ⟨279, 280, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_54 :
    m9t13_07_odBoxOk 2
      ⟨280, 281, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_55 :
    m9t13_07_odBoxOk 2
      ⟨281, 282, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_56 :
    m9t13_07_odBoxOk 2
      ⟨282, 283, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_57 :
    m9t13_07_odBoxOk 2
      ⟨283, 285, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_58 :
    m9t13_07_odBoxOk 2
      ⟨285, 287, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_59 :
    m9t13_07_odBoxOk 2
      ⟨287, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_60 :
    m9t13_07_odBoxOk 2
      ⟨289, 291, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_61 :
    m9t13_07_odBoxOk 2
      ⟨291, 293, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_62 :
    m9t13_07_odBoxOk 2
      ⟨293, 295, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_63 :
    m9t13_07_odBoxOk 2
      ⟨295, 297, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_64 :
    m9t13_07_odBoxOk 2
      ⟨297, 299, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_65 :
    m9t13_07_odBoxOk 2
      ⟨299, 301, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_66 :
    m9t13_07_odBoxOk 2
      ⟨301, 303, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_67 :
    m9t13_07_odBoxOk 2
      ⟨303, 305, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_68 :
    m9t13_07_odBoxOk 2
      ⟨305, 307, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_69 :
    m9t13_07_odBoxOk 2
      ⟨307, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_70 :
    m9t13_07_odBoxOk 2
      ⟨311, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_71 :
    m9t13_07_odBoxOk 2
      ⟨315, 319, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_72 :
    m9t13_07_odBoxOk 2
      ⟨319, 323, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_73 :
    m9t13_07_odBoxOk 2
      ⟨323, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_74 :
    m9t13_07_odBoxOk 2
      ⟨327, 331, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_75 :
    m9t13_07_odBoxOk 2
      ⟨331, 335, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_76 :
    m9t13_07_odBoxOk 2
      ⟨335, 339, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_77 :
    m9t13_07_odBoxOk 2
      ⟨339, 343, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_78 :
    m9t13_07_odBoxOk 2
      ⟨343, 347, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_79 :
    m9t13_07_odBoxOk 2
      ⟨347, 351, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_80 :
    m9t13_07_odBoxOk 2
      ⟨351, 355, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_81 :
    m9t13_07_odBoxOk 2
      ⟨355, 359, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_82 :
    m9t13_07_odBoxOk 2
      ⟨359, 363, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_83 :
    m9t13_07_odBoxOk 2
      ⟨363, 367, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_84 :
    m9t13_07_odBoxOk 2
      ⟨367, 371, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_85 :
    m9t13_07_odBoxOk 2
      ⟨371, 375, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_86 :
    m9t13_07_odBoxOk 2
      ⟨375, 379, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_87 :
    m9t13_07_odBoxOk 2
      ⟨379, 383, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_88 :
    m9t13_07_odBoxOk 2
      ⟨383, 387, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_89 :
    m9t13_07_odBoxOk 2
      ⟨387, 391, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_90 :
    m9t13_07_odBoxOk 2
      ⟨391, 395, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_91 :
    m9t13_07_odBoxOk 2
      ⟨395, 399, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_92 :
    m9t13_07_odBoxOk 2
      ⟨399, 403, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_93 :
    m9t13_07_odBoxOk 2
      ⟨403, 407, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_94 :
    m9t13_07_odBoxOk 2
      ⟨407, 411, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_95 :
    m9t13_07_odBoxOk 2
      ⟨411, 415, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_96 :
    m9t13_07_odBoxOk 2
      ⟨415, 419, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_97 :
    m9t13_07_odBoxOk 2
      ⟨419, 423, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_98 :
    m9t13_07_odBoxOk 2
      ⟨423, 427, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_99 :
    m9t13_07_odBoxOk 2
      ⟨427, 431, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_100 :
    m9t13_07_odBoxOk 2
      ⟨431, 435, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_101 :
    m9t13_07_odBoxOk 2
      ⟨435, 439, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_102 :
    m9t13_07_odBoxOk 2
      ⟨439, 443, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_103 :
    m9t13_07_odBoxOk 2
      ⟨443, 447, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_104 :
    m9t13_07_odBoxOk 2
      ⟨447, 451, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_105 :
    m9t13_07_odBoxOk 2
      ⟨451, 455, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_106 :
    m9t13_07_odBoxOk 2
      ⟨455, 459, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_107 :
    m9t13_07_odBoxOk 2
      ⟨459, 463, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_108 :
    m9t13_07_odBoxOk 2
      ⟨463, 467, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_109 :
    m9t13_07_odBoxOk 2
      ⟨467, 471, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_110 :
    m9t13_07_odBoxOk 2
      ⟨471, 475, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_111 :
    m9t13_07_odBoxOk 2
      ⟨475, 479, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_112 :
    m9t13_07_odBoxOk 2
      ⟨479, 483, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_113 :
    m9t13_07_odBoxOk 2
      ⟨483, 487, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_114 :
    m9t13_07_odBoxOk 2
      ⟨487, 491, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_115 :
    m9t13_07_odBoxOk 2
      ⟨491, 495, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_116 :
    m9t13_07_odBoxOk 2
      ⟨495, 499, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_117 :
    m9t13_07_odBoxOk 2
      ⟨499, 503, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_118 :
    m9t13_07_odBoxOk 2
      ⟨503, 507, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_119 :
    m9t13_07_odBoxOk 2
      ⟨507, 511, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_120 :
    m9t13_07_odBoxOk 2
      ⟨511, 519, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_121 :
    m9t13_07_odBoxOk 2
      ⟨519, 527, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_122 :
    m9t13_07_odBoxOk 2
      ⟨527, 535, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_123 :
    m9t13_07_odBoxOk 2
      ⟨535, 543, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_124 :
    m9t13_07_odBoxOk 2
      ⟨543, 551, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_125 :
    m9t13_07_odBoxOk 2
      ⟨551, 559, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_126 :
    m9t13_07_odBoxOk 2
      ⟨559, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_127 :
    m9t13_07_odBoxOk 2
      ⟨567, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_128 :
    m9t13_07_odBoxOk 2
      ⟨575, 583, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_129 :
    m9t13_07_odBoxOk 2
      ⟨583, 591, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_130 :
    m9t13_07_odBoxOk 2
      ⟨591, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_131 :
    m9t13_07_odBoxOk 2
      ⟨599, 607, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_132 :
    m9t13_07_odBoxOk 2
      ⟨607, 615, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_133 :
    m9t13_07_odBoxOk 2
      ⟨615, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_134 :
    m9t13_07_odBoxOk 2
      ⟨623, 639, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_135 :
    m9t13_07_odBoxOk 2
      ⟨639, 655, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_136 :
    m9t13_07_odBoxOk 2
      ⟨655, 671, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_137 :
    m9t13_07_odBoxOk 2
      ⟨671, 687, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_138 :
    m9t13_07_odBoxOk 2
      ⟨687, 703, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_139 :
    m9t13_07_odBoxOk 2
      ⟨703, 719, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_140 :
    m9t13_07_odBoxOk 2
      ⟨719, 735, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_141 :
    m9t13_07_odBoxOk 2
      ⟨735, 751, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_142 :
    m9t13_07_odBoxOk 2
      ⟨751, 767, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_143 :
    m9t13_07_odBoxOk 2
      ⟨767, 783, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_144 :
    m9t13_07_odBoxOk 2
      ⟨783, 815, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_145 :
    m9t13_07_odBoxOk 2
      ⟨815, 847, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_146 :
    m9t13_07_odBoxOk 2
      ⟨847, 879, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_147 :
    m9t13_07_odBoxOk 2
      ⟨879, 911, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_148 :
    m9t13_07_odBoxOk 2
      ⟨911, 943, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_149 :
    m9t13_07_odBoxOk 2
      ⟨943, 975, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_150 :
    m9t13_07_odBoxOk 2
      ⟨975, 1007, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_151 :
    m9t13_07_odBoxOk 2
      ⟨1007, 1039, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_152 :
    m9t13_07_odBoxOk 2
      ⟨1039, 1071, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_153 :
    m9t13_07_odBoxOk 2
      ⟨1071, 1135, 64, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_154 :
    m9t13_07_odBoxOk 2
      ⟨1135, 1199, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_155 :
    m9t13_07_odBoxOk 2
      ⟨1199, 1263, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_156 :
    m9t13_07_odBoxOk 2
      ⟨1263, 1327, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_157 :
    m9t13_07_odBoxOk 2
      ⟨1327, 1391, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_158 :
    m9t13_07_odBoxOk 2
      ⟨1391, 1455, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_159 :
    m9t13_07_odBoxOk 2
      ⟨1455, 1519, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_160 :
    m9t13_07_odBoxOk 2
      ⟨1519, 1583, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_161 :
    m9t13_07_odBoxOk 2
      ⟨1583, 1711, 64, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_162 :
    m9t13_07_odBoxOk 2
      ⟨1711, 1839, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_163 :
    m9t13_07_odBoxOk 2
      ⟨1839, 1967, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_164 :
    m9t13_07_odBoxOk 2
      ⟨1967, 2095, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_165 :
    m9t13_07_odBoxOk 2
      ⟨2095, 2223, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_166 :
    m9t13_07_odBoxOk 2
      ⟨2223, 2351, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_167 :
    m9t13_07_odBoxOk 2
      ⟨2351, 2479, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_168 :
    m9t13_07_odBoxOk 2
      ⟨2479, 2607, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_169 :
    m9t13_07_odBoxOk 2
      ⟨2607, 2735, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_170 :
    m9t13_07_odBoxOk 2
      ⟨2735, 2991, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_171 :
    m9t13_07_odBoxOk 2
      ⟨2991, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_07_pPos m9t13_07_pNeg m9t13_07_pPosCol m9t13_07_pNegCol
      1032 1034 2819 2820 2000 2
      48 1
      289 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_07_pPos m9t13_07_pNeg m9t13_07_pPosCol m9t13_07_pNegCol
      1032 1034 2819 2820 2000 2
      48 1
      3 1 (m9t13_07_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_59 <|
  hr
private theorem m9t13_07_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_07_pPos m9t13_07_pNeg m9t13_07_pPosCol m9t13_07_pNegCol
      1032 1034 2819 2820 2000 2
      48 1
      511 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_07_pPos m9t13_07_pNeg m9t13_07_pPosCol m9t13_07_pNegCol
      1032 1034 2819 2820 2000 2
      48 1
      289 64 (m9t13_07_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_119 <|
  hr
private theorem m9t13_07_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_07_pPos m9t13_07_pNeg m9t13_07_pPosCol m9t13_07_pNegCol
      1032 1034 2819 2820 2000 2
      48 1
      511 64 m9t13_07_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od2_171 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t13_07_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_07_pPos m9t13_07_pNeg m9t13_07_pPosCol m9t13_07_pNegCol
      1032 1034 2819 2820 2000 2
      48 1
      3 1 m9t13_07_od2_boxes = true :=
  m9t13_07_od2_ok_s0 <|
  m9t13_07_od2_ok_s1 <|
  m9t13_07_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
