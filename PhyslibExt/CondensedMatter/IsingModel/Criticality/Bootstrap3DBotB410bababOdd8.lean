/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bababCore

/-!
# Mixed Odd Chunk 8 for `[0.517,0.51735]x[1.374375,1.375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b4_10babab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10babab_od8_0 :
    b4_10babab_odBoxOk 8
      ⟨72, 73, 8, 39, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_1 :
    b4_10babab_odBoxOk 8
      ⟨73, 74, 8, 39, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_2 :
    b4_10babab_odBoxOk 8
      ⟨74, 75, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_3 :
    b4_10babab_odBoxOk 8
      ⟨150, 151, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_4 :
    b4_10babab_odBoxOk 8
      ⟨151, 152, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_5 :
    b4_10babab_odBoxOk 8
      ⟨152, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_6 :
    b4_10babab_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_7 :
    b4_10babab_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_8 :
    b4_10babab_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_9 :
    b4_10babab_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_10 :
    b4_10babab_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_11 :
    b4_10babab_odBoxOk 8
      ⟨158, 159, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_12 :
    b4_10babab_odBoxOk 8
      ⟨318, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_13 :
    b4_10babab_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_14 :
    b4_10babab_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_15 :
    b4_10babab_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_16 :
    b4_10babab_odBoxOk 8
      ⟨322, 323, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_17 :
    b4_10babab_odBoxOk 8
      ⟨323, 324, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_18 :
    b4_10babab_odBoxOk 8
      ⟨648, 649, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_19 :
    b4_10babab_odBoxOk 8
      ⟨649, 650, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_20 :
    b4_10babab_odBoxOk 8
      ⟨650, 651, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_21 :
    b4_10babab_odBoxOk 8
      ⟨651, 652, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_22 :
    b4_10babab_odBoxOk 8
      ⟨652, 653, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_23 :
    b4_10babab_odBoxOk 8
      ⟨653, 654, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_24 :
    b4_10babab_odBoxOk 8
      ⟨654, 655, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_25 :
    b4_10babab_odBoxOk 8
      ⟨655, 656, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_26 :
    b4_10babab_odBoxOk 8
      ⟨656, 657, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_27 :
    b4_10babab_odBoxOk 8
      ⟨657, 658, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_28 :
    b4_10babab_odBoxOk 8
      ⟨658, 659, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_29 :
    b4_10babab_odBoxOk 8
      ⟨659, 660, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_30 :
    b4_10babab_odBoxOk 8
      ⟨660, 661, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_31 :
    b4_10babab_odBoxOk 8
      ⟨661, 662, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_32 :
    b4_10babab_odBoxOk 8
      ⟨331, 332, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_33 :
    b4_10babab_odBoxOk 8
      ⟨332, 333, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_34 :
    b4_10babab_odBoxOk 8
      ⟨333, 334, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_35 :
    b4_10babab_odBoxOk 8
      ⟨334, 335, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_36 :
    b4_10babab_odBoxOk 8
      ⟨335, 336, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_37 :
    b4_10babab_odBoxOk 8
      ⟨336, 337, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_38 :
    b4_10babab_odBoxOk 8
      ⟨337, 338, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_39 :
    b4_10babab_odBoxOk 8
      ⟨338, 339, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_40 :
    b4_10babab_odBoxOk 8
      ⟨339, 341, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_41 :
    b4_10babab_odBoxOk 8
      ⟨341, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_42 :
    b4_10babab_odBoxOk 8
      ⟨343, 345, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_43 :
    b4_10babab_odBoxOk 8
      ⟨345, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_44 :
    b4_10babab_odBoxOk 8
      ⟨347, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_45 :
    b4_10babab_odBoxOk 8
      ⟨349, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_46 :
    b4_10babab_odBoxOk 8
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_47 :
    b4_10babab_odBoxOk 8
      ⟨353, 355, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_48 :
    b4_10babab_odBoxOk 8
      ⟨355, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_49 :
    b4_10babab_odBoxOk 8
      ⟨357, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_50 :
    b4_10babab_odBoxOk 8
      ⟨359, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_51 :
    b4_10babab_odBoxOk 8
      ⟨361, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_52 :
    b4_10babab_odBoxOk 8
      ⟨363, 367, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_53 :
    b4_10babab_odBoxOk 8
      ⟨367, 371, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_54 :
    b4_10babab_odBoxOk 8
      ⟨371, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_55 :
    b4_10babab_odBoxOk 8
      ⟨375, 379, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_56 :
    b4_10babab_odBoxOk 8
      ⟨379, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_57 :
    b4_10babab_odBoxOk 8
      ⟨383, 387, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_58 :
    b4_10babab_odBoxOk 8
      ⟨387, 391, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_59 :
    b4_10babab_odBoxOk 8
      ⟨391, 395, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_60 :
    b4_10babab_odBoxOk 8
      ⟨395, 399, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_61 :
    b4_10babab_odBoxOk 8
      ⟨399, 403, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_62 :
    b4_10babab_odBoxOk 8
      ⟨403, 407, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_63 :
    b4_10babab_odBoxOk 8
      ⟨407, 411, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_64 :
    b4_10babab_odBoxOk 8
      ⟨411, 415, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_65 :
    b4_10babab_odBoxOk 8
      ⟨415, 419, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_66 :
    b4_10babab_odBoxOk 8
      ⟨419, 423, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_67 :
    b4_10babab_odBoxOk 8
      ⟨423, 427, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_68 :
    b4_10babab_odBoxOk 8
      ⟨427, 431, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_69 :
    b4_10babab_odBoxOk 8
      ⟨431, 435, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_70 :
    b4_10babab_odBoxOk 8
      ⟨435, 439, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_71 :
    b4_10babab_odBoxOk 8
      ⟨439, 443, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_72 :
    b4_10babab_odBoxOk 8
      ⟨443, 447, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_73 :
    b4_10babab_odBoxOk 8
      ⟨447, 451, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_74 :
    b4_10babab_odBoxOk 8
      ⟨451, 455, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_75 :
    b4_10babab_odBoxOk 8
      ⟨455, 459, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_76 :
    b4_10babab_odBoxOk 8
      ⟨459, 463, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_77 :
    b4_10babab_odBoxOk 8
      ⟨463, 471, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_78 :
    b4_10babab_odBoxOk 8
      ⟨471, 479, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_79 :
    b4_10babab_odBoxOk 8
      ⟨479, 487, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_80 :
    b4_10babab_odBoxOk 8
      ⟨487, 495, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_81 :
    b4_10babab_odBoxOk 8
      ⟨495, 503, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_82 :
    b4_10babab_odBoxOk 8
      ⟨503, 511, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_83 :
    b4_10babab_odBoxOk 8
      ⟨511, 519, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_84 :
    b4_10babab_odBoxOk 8
      ⟨519, 527, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_85 :
    b4_10babab_odBoxOk 8
      ⟨527, 535, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_86 :
    b4_10babab_odBoxOk 8
      ⟨535, 543, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_87 :
    b4_10babab_odBoxOk 8
      ⟨543, 551, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_88 :
    b4_10babab_odBoxOk 8
      ⟨551, 559, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_89 :
    b4_10babab_odBoxOk 8
      ⟨559, 567, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_90 :
    b4_10babab_odBoxOk 8
      ⟨567, 575, 32, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_91 :
    b4_10babab_odBoxOk 8
      ⟨575, 583, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_92 :
    b4_10babab_odBoxOk 8
      ⟨583, 591, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_93 :
    b4_10babab_odBoxOk 8
      ⟨591, 599, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_94 :
    b4_10babab_odBoxOk 8
      ⟨599, 607, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_95 :
    b4_10babab_odBoxOk 8
      ⟨607, 615, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_96 :
    b4_10babab_odBoxOk 8
      ⟨615, 623, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_97 :
    b4_10babab_odBoxOk 8
      ⟨623, 639, 32, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_98 :
    b4_10babab_odBoxOk 8
      ⟨639, 655, 32, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_99 :
    b4_10babab_odBoxOk 8
      ⟨655, 671, 32, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_100 :
    b4_10babab_odBoxOk 8
      ⟨671, 687, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_101 :
    b4_10babab_odBoxOk 8
      ⟨687, 703, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_102 :
    b4_10babab_odBoxOk 8
      ⟨703, 719, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_103 :
    b4_10babab_odBoxOk 8
      ⟨719, 735, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_104 :
    b4_10babab_odBoxOk 8
      ⟨735, 751, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_105 :
    b4_10babab_odBoxOk 8
      ⟨751, 767, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_106 :
    b4_10babab_odBoxOk 8
      ⟨767, 783, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_107 :
    b4_10babab_odBoxOk 8
      ⟨783, 799, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_108 :
    b4_10babab_odBoxOk 8
      ⟨799, 815, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_109 :
    b4_10babab_odBoxOk 8
      ⟨815, 831, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_110 :
    b4_10babab_odBoxOk 8
      ⟨831, 847, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_111 :
    b4_10babab_odBoxOk 8
      ⟨847, 863, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_112 :
    b4_10babab_odBoxOk 8
      ⟨863, 895, 32, 22, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_113 :
    b4_10babab_odBoxOk 8
      ⟨895, 927, 32, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_114 :
    b4_10babab_odBoxOk 8
      ⟨927, 959, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_115 :
    b4_10babab_odBoxOk 8
      ⟨959, 991, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_116 :
    b4_10babab_odBoxOk 8
      ⟨991, 1023, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_117 :
    b4_10babab_odBoxOk 8
      ⟨1023, 1055, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_118 :
    b4_10babab_odBoxOk 8
      ⟨1055, 1087, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_119 :
    b4_10babab_odBoxOk 8
      ⟨1087, 1119, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_120 :
    b4_10babab_odBoxOk 8
      ⟨1119, 1151, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_121 :
    b4_10babab_odBoxOk 8
      ⟨1151, 1183, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_122 :
    b4_10babab_odBoxOk 8
      ⟨1183, 1215, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_123 :
    b4_10babab_odBoxOk 8
      ⟨1215, 1247, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_124 :
    b4_10babab_odBoxOk 8
      ⟨1247, 1279, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_125 :
    b4_10babab_odBoxOk 8
      ⟨1279, 1311, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_126 :
    b4_10babab_odBoxOk 8
      ⟨1311, 1343, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_127 :
    b4_10babab_odBoxOk 8
      ⟨1343, 1407, 32, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_128 :
    b4_10babab_odBoxOk 8
      ⟨1407, 1471, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_129 :
    b4_10babab_odBoxOk 8
      ⟨1471, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 8
      48 1
      395 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 8
      48 1
      9 1 (b4_10babab_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_59 <|
  hr
private theorem b4_10babab_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 8
      48 1
      1119 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 8
      48 1
      395 32 (b4_10babab_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_119 <|
  hr
private theorem b4_10babab_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 8
      48 1
      1119 32 b4_10babab_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od8_129 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_10babab_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 8
      48 1
      9 1 b4_10babab_od8_boxes = true :=
  b4_10babab_od8_ok_s0 <|
  b4_10babab_od8_ok_s1 <|
  b4_10babab_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
