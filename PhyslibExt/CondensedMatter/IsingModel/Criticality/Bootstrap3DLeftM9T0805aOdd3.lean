/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805aCore

/-!
# Mixed Odd Chunk 3 for `[0.516,0.5165]x[1.3985,1.399]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t08_05a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_05a_od3_0 :
    m9t08_05a_odBoxOk 3
      ⟨256, 257, 64, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_1 :
    m9t08_05a_odBoxOk 3
      ⟨257, 259, 64, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_2 :
    m9t08_05a_odBoxOk 3
      ⟨259, 261, 64, 56, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_3 :
    m9t08_05a_odBoxOk 3
      ⟨261, 263, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_4 :
    m9t08_05a_odBoxOk 3
      ⟨263, 265, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_5 :
    m9t08_05a_odBoxOk 3
      ⟨265, 267, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_6 :
    m9t08_05a_odBoxOk 3
      ⟨267, 269, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_7 :
    m9t08_05a_odBoxOk 3
      ⟨269, 271, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_8 :
    m9t08_05a_odBoxOk 3
      ⟨271, 273, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_9 :
    m9t08_05a_odBoxOk 3
      ⟨273, 275, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_10 :
    m9t08_05a_odBoxOk 3
      ⟨275, 277, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_11 :
    m9t08_05a_odBoxOk 3
      ⟨277, 279, 64, 56, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_12 :
    m9t08_05a_odBoxOk 3
      ⟨279, 281, 64, 56, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_13 :
    m9t08_05a_odBoxOk 3
      ⟨281, 283, 64, 56, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_14 :
    m9t08_05a_odBoxOk 3
      ⟨283, 285, 64, 56, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_15 :
    m9t08_05a_odBoxOk 3
      ⟨285, 287, 64, 56, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_16 :
    m9t08_05a_odBoxOk 3
      ⟨287, 289, 64, 56, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_17 :
    m9t08_05a_odBoxOk 3
      ⟨289, 290, 64, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_18 :
    m9t08_05a_odBoxOk 3
      ⟨580, 581, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_19 :
    m9t08_05a_odBoxOk 3
      ⟨581, 582, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_20 :
    m9t08_05a_odBoxOk 3
      ⟨582, 583, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_21 :
    m9t08_05a_odBoxOk 3
      ⟨583, 584, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_22 :
    m9t08_05a_odBoxOk 3
      ⟨584, 585, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_23 :
    m9t08_05a_odBoxOk 3
      ⟨585, 586, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_24 :
    m9t08_05a_odBoxOk 3
      ⟨586, 587, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_25 :
    m9t08_05a_odBoxOk 3
      ⟨587, 588, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_26 :
    m9t08_05a_odBoxOk 3
      ⟨588, 589, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_27 :
    m9t08_05a_odBoxOk 3
      ⟨589, 590, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_28 :
    m9t08_05a_odBoxOk 3
      ⟨590, 591, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_29 :
    m9t08_05a_odBoxOk 3
      ⟨591, 592, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_30 :
    m9t08_05a_odBoxOk 3
      ⟨592, 593, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_31 :
    m9t08_05a_odBoxOk 3
      ⟨593, 594, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_32 :
    m9t08_05a_odBoxOk 3
      ⟨594, 595, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_33 :
    m9t08_05a_odBoxOk 3
      ⟨595, 596, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_34 :
    m9t08_05a_odBoxOk 3
      ⟨596, 597, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_35 :
    m9t08_05a_odBoxOk 3
      ⟨597, 598, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_36 :
    m9t08_05a_odBoxOk 3
      ⟨598, 599, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_37 :
    m9t08_05a_odBoxOk 3
      ⟨599, 600, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_38 :
    m9t08_05a_odBoxOk 3
      ⟨300, 301, 64, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_39 :
    m9t08_05a_odBoxOk 3
      ⟨301, 302, 64, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_40 :
    m9t08_05a_odBoxOk 3
      ⟨302, 303, 64, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_41 :
    m9t08_05a_odBoxOk 3
      ⟨303, 304, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_42 :
    m9t08_05a_odBoxOk 3
      ⟨304, 305, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_43 :
    m9t08_05a_odBoxOk 3
      ⟨305, 306, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_44 :
    m9t08_05a_odBoxOk 3
      ⟨306, 307, 64, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_45 :
    m9t08_05a_odBoxOk 3
      ⟨307, 308, 64, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_46 :
    m9t08_05a_odBoxOk 3
      ⟨308, 309, 64, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_47 :
    m9t08_05a_odBoxOk 3
      ⟨309, 311, 64, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_48 :
    m9t08_05a_odBoxOk 3
      ⟨311, 313, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_49 :
    m9t08_05a_odBoxOk 3
      ⟨313, 315, 64, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_50 :
    m9t08_05a_odBoxOk 3
      ⟨315, 317, 64, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_51 :
    m9t08_05a_odBoxOk 3
      ⟨317, 319, 64, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_52 :
    m9t08_05a_odBoxOk 3
      ⟨319, 321, 64, 56, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_53 :
    m9t08_05a_odBoxOk 3
      ⟨321, 323, 64, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_54 :
    m9t08_05a_odBoxOk 3
      ⟨323, 325, 64, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_55 :
    m9t08_05a_odBoxOk 3
      ⟨325, 327, 64, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_56 :
    m9t08_05a_odBoxOk 3
      ⟨327, 331, 64, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_57 :
    m9t08_05a_odBoxOk 3
      ⟨331, 335, 64, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_58 :
    m9t08_05a_odBoxOk 3
      ⟨335, 339, 64, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_59 :
    m9t08_05a_odBoxOk 3
      ⟨339, 343, 64, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_60 :
    m9t08_05a_odBoxOk 3
      ⟨343, 347, 64, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_61 :
    m9t08_05a_odBoxOk 3
      ⟨347, 351, 64, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_62 :
    m9t08_05a_odBoxOk 3
      ⟨351, 355, 64, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_63 :
    m9t08_05a_odBoxOk 3
      ⟨355, 359, 64, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_64 :
    m9t08_05a_odBoxOk 3
      ⟨359, 363, 64, 55, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_65 :
    m9t08_05a_odBoxOk 3
      ⟨363, 367, 64, 55, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_66 :
    m9t08_05a_odBoxOk 3
      ⟨367, 371, 64, 55, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_67 :
    m9t08_05a_odBoxOk 3
      ⟨371, 375, 64, 55, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_68 :
    m9t08_05a_odBoxOk 3
      ⟨375, 383, 64, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_69 :
    m9t08_05a_odBoxOk 3
      ⟨383, 391, 64, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_70 :
    m9t08_05a_odBoxOk 3
      ⟨391, 399, 64, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_71 :
    m9t08_05a_odBoxOk 3
      ⟨399, 407, 64, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_72 :
    m9t08_05a_odBoxOk 3
      ⟨407, 415, 64, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_73 :
    m9t08_05a_odBoxOk 3
      ⟨415, 423, 64, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_74 :
    m9t08_05a_odBoxOk 3
      ⟨423, 431, 64, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_75 :
    m9t08_05a_odBoxOk 3
      ⟨431, 439, 64, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_76 :
    m9t08_05a_odBoxOk 3
      ⟨439, 447, 64, 54, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_77 :
    m9t08_05a_odBoxOk 3
      ⟨447, 455, 64, 54, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_78 :
    m9t08_05a_odBoxOk 3
      ⟨455, 463, 64, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_79 :
    m9t08_05a_odBoxOk 3
      ⟨463, 471, 64, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_80 :
    m9t08_05a_odBoxOk 3
      ⟨471, 479, 64, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_81 :
    m9t08_05a_odBoxOk 3
      ⟨479, 487, 64, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_82 :
    m9t08_05a_odBoxOk 3
      ⟨487, 495, 64, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_83 :
    m9t08_05a_odBoxOk 3
      ⟨495, 503, 64, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_84 :
    m9t08_05a_odBoxOk 3
      ⟨503, 511, 64, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_85 :
    m9t08_05a_odBoxOk 3
      ⟨511, 519, 64, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_86 :
    m9t08_05a_odBoxOk 3
      ⟨519, 527, 64, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_87 :
    m9t08_05a_odBoxOk 3
      ⟨527, 535, 64, 52, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_88 :
    m9t08_05a_odBoxOk 3
      ⟨535, 543, 64, 52, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_89 :
    m9t08_05a_odBoxOk 3
      ⟨543, 551, 64, 52, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_90 :
    m9t08_05a_odBoxOk 3
      ⟨551, 559, 64, 52, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_91 :
    m9t08_05a_odBoxOk 3
      ⟨559, 567, 64, 52, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_92 :
    m9t08_05a_odBoxOk 3
      ⟨567, 575, 64, 52, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_93 :
    m9t08_05a_odBoxOk 3
      ⟨575, 583, 64, 52, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_94 :
    m9t08_05a_odBoxOk 3
      ⟨583, 591, 64, 51, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_95 :
    m9t08_05a_odBoxOk 3
      ⟨591, 599, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_96 :
    m9t08_05a_odBoxOk 3
      ⟨599, 607, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_97 :
    m9t08_05a_odBoxOk 3
      ⟨607, 615, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_98 :
    m9t08_05a_odBoxOk 3
      ⟨615, 623, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_99 :
    m9t08_05a_odBoxOk 3
      ⟨623, 631, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_100 :
    m9t08_05a_odBoxOk 3
      ⟨631, 639, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_101 :
    m9t08_05a_odBoxOk 3
      ⟨639, 647, 64, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_102 :
    m9t08_05a_odBoxOk 3
      ⟨647, 655, 64, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_103 :
    m9t08_05a_odBoxOk 3
      ⟨655, 663, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_104 :
    m9t08_05a_odBoxOk 3
      ⟨663, 671, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_105 :
    m9t08_05a_odBoxOk 3
      ⟨671, 679, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_106 :
    m9t08_05a_odBoxOk 3
      ⟨679, 683, 64, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_107 :
    m9t08_05a_odBoxOk 3
      ⟨683, 687, 64, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_108 :
    m9t08_05a_odBoxOk 3
      ⟨687, 691, 64, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_109 :
    m9t08_05a_odBoxOk 3
      ⟨691, 695, 64, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_110 :
    m9t08_05a_odBoxOk 3
      ⟨695, 699, 64, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_111 :
    m9t08_05a_odBoxOk 3
      ⟨699, 703, 64, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_112 :
    m9t08_05a_odBoxOk 3
      ⟨703, 707, 64, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_113 :
    m9t08_05a_odBoxOk 3
      ⟨707, 711, 64, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_114 :
    m9t08_05a_odBoxOk 3
      ⟨711, 715, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_115 :
    m9t08_05a_odBoxOk 3
      ⟨715, 719, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_116 :
    m9t08_05a_odBoxOk 3
      ⟨719, 723, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_117 :
    m9t08_05a_odBoxOk 3
      ⟨723, 727, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_118 :
    m9t08_05a_odBoxOk 3
      ⟨727, 731, 64, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_119 :
    m9t08_05a_odBoxOk 3
      ⟨731, 733, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_120 :
    m9t08_05a_odBoxOk 3
      ⟨733, 735, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_121 :
    m9t08_05a_odBoxOk 3
      ⟨735, 737, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_122 :
    m9t08_05a_odBoxOk 3
      ⟨737, 739, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_123 :
    m9t08_05a_odBoxOk 3
      ⟨739, 741, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_124 :
    m9t08_05a_odBoxOk 3
      ⟨741, 743, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_125 :
    m9t08_05a_odBoxOk 3
      ⟨743, 745, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_126 :
    m9t08_05a_odBoxOk 3
      ⟨745, 747, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_127 :
    m9t08_05a_odBoxOk 3
      ⟨747, 749, 64, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_128 :
    m9t08_05a_odBoxOk 3
      ⟨749, 751, 64, 49, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_129 :
    m9t08_05a_odBoxOk 3
      ⟨751, 753, 64, 49, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_130 :
    m9t08_05a_odBoxOk 3
      ⟨753, 755, 64, 49, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_131 :
    m9t08_05a_odBoxOk 3
      ⟨755, 757, 64, 49, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_132 :
    m9t08_05a_odBoxOk 3
      ⟨757, 759, 64, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_133 :
    m9t08_05a_odBoxOk 3
      ⟨759, 761, 64, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_134 :
    m9t08_05a_odBoxOk 3
      ⟨761, 763, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_135 :
    m9t08_05a_odBoxOk 3
      ⟨763, 765, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_136 :
    m9t08_05a_odBoxOk 3
      ⟨765, 767, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_137 :
    m9t08_05a_odBoxOk 3
      ⟨767, 769, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_138 :
    m9t08_05a_odBoxOk 3
      ⟨769, 771, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_139 :
    m9t08_05a_odBoxOk 3
      ⟨771, 773, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_140 :
    m9t08_05a_odBoxOk 3
      ⟨773, 777, 64, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_141 :
    m9t08_05a_odBoxOk 3
      ⟨777, 781, 64, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_142 :
    m9t08_05a_odBoxOk 3
      ⟨781, 785, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_143 :
    m9t08_05a_odBoxOk 3
      ⟨785, 789, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_144 :
    m9t08_05a_odBoxOk 3
      ⟨789, 793, 64, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_145 :
    m9t08_05a_odBoxOk 3
      ⟨793, 797, 64, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_146 :
    m9t08_05a_odBoxOk 3
      ⟨797, 801, 64, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_147 :
    m9t08_05a_odBoxOk 3
      ⟨801, 805, 64, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_148 :
    m9t08_05a_odBoxOk 3
      ⟨805, 809, 64, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_149 :
    m9t08_05a_odBoxOk 3
      ⟨809, 813, 64, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_150 :
    m9t08_05a_odBoxOk 3
      ⟨813, 821, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_151 :
    m9t08_05a_odBoxOk 3
      ⟨821, 829, 64, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_152 :
    m9t08_05a_odBoxOk 3
      ⟨829, 837, 64, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_153 :
    m9t08_05a_odBoxOk 3
      ⟨837, 845, 64, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_154 :
    m9t08_05a_odBoxOk 3
      ⟨845, 853, 64, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_155 :
    m9t08_05a_odBoxOk 3
      ⟨853, 861, 64, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_156 :
    m9t08_05a_odBoxOk 3
      ⟨861, 869, 64, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_157 :
    m9t08_05a_odBoxOk 3
      ⟨869, 877, 64, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_158 :
    m9t08_05a_odBoxOk 3
      ⟨877, 885, 64, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_159 :
    m9t08_05a_odBoxOk 3
      ⟨885, 893, 64, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_160 :
    m9t08_05a_odBoxOk 3
      ⟨893, 901, 64, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_161 :
    m9t08_05a_odBoxOk 3
      ⟨901, 917, 64, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_162 :
    m9t08_05a_odBoxOk 3
      ⟨917, 933, 64, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_163 :
    m9t08_05a_odBoxOk 3
      ⟨933, 949, 64, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_164 :
    m9t08_05a_odBoxOk 3
      ⟨949, 965, 64, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_165 :
    m9t08_05a_odBoxOk 3
      ⟨965, 981, 64, 45, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_166 :
    m9t08_05a_odBoxOk 3
      ⟨981, 997, 64, 45, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_167 :
    m9t08_05a_odBoxOk 3
      ⟨997, 1013, 64, 45, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_168 :
    m9t08_05a_odBoxOk 3
      ⟨1013, 1029, 64, 45, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_169 :
    m9t08_05a_odBoxOk 3
      ⟨1029, 1045, 64, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_170 :
    m9t08_05a_odBoxOk 3
      ⟨1045, 1061, 64, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_171 :
    m9t08_05a_odBoxOk 3
      ⟨1061, 1077, 64, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_172 :
    m9t08_05a_odBoxOk 3
      ⟨1077, 1093, 64, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_173 :
    m9t08_05a_odBoxOk 3
      ⟨1093, 1125, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_174 :
    m9t08_05a_odBoxOk 3
      ⟨1125, 1157, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_175 :
    m9t08_05a_odBoxOk 3
      ⟨1157, 1189, 64, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_176 :
    m9t08_05a_odBoxOk 3
      ⟨1189, 1221, 64, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_177 :
    m9t08_05a_odBoxOk 3
      ⟨1221, 1253, 64, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_178 :
    m9t08_05a_odBoxOk 3
      ⟨1253, 1285, 64, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_179 :
    m9t08_05a_odBoxOk 3
      ⟨1285, 1317, 64, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_180 :
    m9t08_05a_odBoxOk 3
      ⟨1317, 1349, 64, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_181 :
    m9t08_05a_odBoxOk 3
      ⟨1349, 1381, 64, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_182 :
    m9t08_05a_odBoxOk 3
      ⟨1381, 1413, 64, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_183 :
    m9t08_05a_odBoxOk 3
      ⟨1413, 1445, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_184 :
    m9t08_05a_odBoxOk 3
      ⟨1445, 1477, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_185 :
    m9t08_05a_odBoxOk 3
      ⟨1477, 1509, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_186 :
    m9t08_05a_odBoxOk 3
      ⟨1509, 1573, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_187 :
    m9t08_05a_odBoxOk 3
      ⟨1573, 1637, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_188 :
    m9t08_05a_odBoxOk 3
      ⟨1637, 1701, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_189 :
    m9t08_05a_odBoxOk 3
      ⟨1701, 1765, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_190 :
    m9t08_05a_odBoxOk 3
      ⟨1765, 1829, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_191 :
    m9t08_05a_odBoxOk 3
      ⟨1829, 1893, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_192 :
    m9t08_05a_odBoxOk 3
      ⟨1893, 1957, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_193 :
    m9t08_05a_odBoxOk 3
      ⟨1957, 2021, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_194 :
    m9t08_05a_odBoxOk 3
      ⟨2021, 2085, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_195 :
    m9t08_05a_odBoxOk 3
      ⟨2085, 2149, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_196 :
    m9t08_05a_odBoxOk 3
      ⟨2149, 2213, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_197 :
    m9t08_05a_odBoxOk 3
      ⟨2213, 2277, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_198 :
    m9t08_05a_odBoxOk 3
      ⟨2277, 2341, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_199 :
    m9t08_05a_odBoxOk 3
      ⟨2341, 2405, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_200 :
    m9t08_05a_odBoxOk 3
      ⟨2405, 2533, 64, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_201 :
    m9t08_05a_odBoxOk 3
      ⟨2533, 2661, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_202 :
    m9t08_05a_odBoxOk 3
      ⟨2661, 2789, 64, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_203 :
    m9t08_05a_odBoxOk 3
      ⟨2789, 2917, 64, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_204 :
    m9t08_05a_odBoxOk 3
      ⟨2917, 3045, 64, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_205 :
    m9t08_05a_odBoxOk 3
      ⟨3045, 3173, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_206 :
    m9t08_05a_odBoxOk 3
      ⟨3173, 3301, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_207 :
    m9t08_05a_odBoxOk 3
      ⟨3301, 3429, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_208 :
    m9t08_05a_odBoxOk 3
      ⟨3429, 3557, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_209 :
    m9t08_05a_odBoxOk 3
      ⟨3557, 3685, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_210 :
    m9t08_05a_odBoxOk 3
      ⟨3685, 3840, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05a_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05a_pPos m9t08_05a_pNeg m9t08_05a_pPosCol m9t08_05a_pNegCol
      1032 1033 2797 2798 2000 3
      60 1
      343 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05a_pPos m9t08_05a_pNeg m9t08_05a_pPosCol m9t08_05a_pNegCol
      1032 1033 2797 2798 2000 3
      60 1
      4 1 (m9t08_05a_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_59 <|
  hr
private theorem m9t08_05a_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05a_pPos m9t08_05a_pNeg m9t08_05a_pPosCol m9t08_05a_pNegCol
      1032 1033 2797 2798 2000 3
      60 1
      733 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05a_pPos m9t08_05a_pNeg m9t08_05a_pPosCol m9t08_05a_pNegCol
      1032 1033 2797 2798 2000 3
      60 1
      343 64 (m9t08_05a_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_119 <|
  hr
private theorem m9t08_05a_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05a_pPos m9t08_05a_pNeg m9t08_05a_pPosCol m9t08_05a_pNegCol
      1032 1033 2797 2798 2000 3
      60 1
      1317 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05a_pPos m9t08_05a_pNeg m9t08_05a_pPosCol m9t08_05a_pNegCol
      1032 1033 2797 2798 2000 3
      60 1
      733 64 (m9t08_05a_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_179 <|
  hr
private theorem m9t08_05a_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05a_pPos m9t08_05a_pNeg m9t08_05a_pPosCol m9t08_05a_pNegCol
      1032 1033 2797 2798 2000 3
      60 1
      1317 64 m9t08_05a_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_od3_210 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_05a_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05a_pPos m9t08_05a_pNeg m9t08_05a_pPosCol m9t08_05a_pNegCol
      1032 1033 2797 2798 2000 3
      60 1
      4 1 m9t08_05a_od3_boxes = true :=
  m9t08_05a_od3_ok_s0 <|
  m9t08_05a_od3_ok_s1 <|
  m9t08_05a_od3_ok_s2 <|
  m9t08_05a_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
