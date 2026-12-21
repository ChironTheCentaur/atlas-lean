/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP003Core

/-!
# Parent Odd Continuum Chunk 1 for `[517/1000,5177/10000]x[1399/1000,6997/5000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp003_od1_s0_0 :
    pcp003_odBoxOk 1
      ⟨32, 33, 16, 46, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_1 :
    pcp003_odBoxOk 1
      ⟨33, 34, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_2 :
    pcp003_odBoxOk 1
      ⟨34, 35, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_3 :
    pcp003_odBoxOk 1
      ⟨35, 37, 16, 46, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_4 :
    pcp003_odBoxOk 1
      ⟨37, 39, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_5 :
    pcp003_odBoxOk 1
      ⟨39, 41, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_6 :
    pcp003_odBoxOk 1
      ⟨41, 42, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_7 :
    pcp003_odBoxOk 1
      ⟨42, 43, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_8 :
    pcp003_odBoxOk 1
      ⟨43, 44, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_9 :
    pcp003_odBoxOk 1
      ⟨22, 23, 8, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_10 :
    pcp003_odBoxOk 1
      ⟨23, 24, 8, 46, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_11 :
    pcp003_odBoxOk 1
      ⟨24, 25, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_12 :
    pcp003_odBoxOk 1
      ⟨25, 26, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_13 :
    pcp003_odBoxOk 1
      ⟨26, 27, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_14 :
    pcp003_odBoxOk 1
      ⟨27, 28, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_15 :
    pcp003_odBoxOk 1
      ⟨28, 29, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_16 :
    pcp003_odBoxOk 1
      ⟨29, 30, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_17 :
    pcp003_odBoxOk 1
      ⟨30, 31, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_18 :
    pcp003_odBoxOk 1
      ⟨31, 32, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_19 :
    pcp003_odBoxOk 1
      ⟨32, 33, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_20 :
    pcp003_odBoxOk 1
      ⟨33, 34, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_21 :
    pcp003_odBoxOk 1
      ⟨34, 35, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_22 :
    pcp003_odBoxOk 1
      ⟨35, 36, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_23 :
    pcp003_odBoxOk 1
      ⟨36, 37, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_24 :
    pcp003_odBoxOk 1
      ⟨37, 38, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_25 :
    pcp003_odBoxOk 1
      ⟨38, 39, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_26 :
    pcp003_odBoxOk 1
      ⟨39, 41, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_27 :
    pcp003_odBoxOk 1
      ⟨41, 43, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_28 :
    pcp003_odBoxOk 1
      ⟨43, 45, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_29 :
    pcp003_odBoxOk 1
      ⟨45, 47, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_30 :
    pcp003_odBoxOk 1
      ⟨47, 49, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_31 :
    pcp003_odBoxOk 1
      ⟨49, 51, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_32 :
    pcp003_odBoxOk 1
      ⟨51, 53, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_33 :
    pcp003_odBoxOk 1
      ⟨53, 55, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_34 :
    pcp003_odBoxOk 1
      ⟨55, 57, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_35 :
    pcp003_odBoxOk 1
      ⟨57, 58, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_36 :
    pcp003_odBoxOk 1
      ⟨58, 59, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_37 :
    pcp003_odBoxOk 1
      ⟨59, 60, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_38 :
    pcp003_odBoxOk 1
      ⟨60, 61, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_39 :
    pcp003_odBoxOk 1
      ⟨61, 62, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_40 :
    pcp003_odBoxOk 1
      ⟨62, 63, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_41 :
    pcp003_odBoxOk 1
      ⟨63, 64, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_42 :
    pcp003_odBoxOk 1
      ⟨64, 65, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_43 :
    pcp003_odBoxOk 1
      ⟨65, 66, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_44 :
    pcp003_odBoxOk 1
      ⟨66, 67, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_45 :
    pcp003_odBoxOk 1
      ⟨67, 68, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_46 :
    pcp003_odBoxOk 1
      ⟨68, 69, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_47 :
    pcp003_odBoxOk 1
      ⟨69, 70, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_48 :
    pcp003_odBoxOk 1
      ⟨70, 71, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_49 :
    pcp003_odBoxOk 1
      ⟨71, 72, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_50 :
    pcp003_odBoxOk 1
      ⟨72, 73, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_51 :
    pcp003_odBoxOk 1
      ⟨146, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_52 :
    pcp003_odBoxOk 1
      ⟨147, 148, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_53 :
    pcp003_odBoxOk 1
      ⟨148, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_54 :
    pcp003_odBoxOk 1
      ⟨149, 150, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_55 :
    pcp003_odBoxOk 1
      ⟨150, 151, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_56 :
    pcp003_odBoxOk 1
      ⟨151, 152, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_57 :
    pcp003_odBoxOk 1
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_58 :
    pcp003_odBoxOk 1
      ⟨153, 154, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_59 :
    pcp003_odBoxOk 1
      ⟨154, 155, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_60 :
    pcp003_odBoxOk 1
      ⟨155, 156, 16, 39, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_61 :
    pcp003_odBoxOk 1
      ⟨312, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_62 :
    pcp003_odBoxOk 1
      ⟨313, 314, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_63 :
    pcp003_odBoxOk 1
      ⟨314, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_64 :
    pcp003_odBoxOk 1
      ⟨315, 316, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_65 :
    pcp003_odBoxOk 1
      ⟨316, 317, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_66 :
    pcp003_odBoxOk 1
      ⟨317, 318, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_67 :
    pcp003_odBoxOk 1
      ⟨318, 319, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_68 :
    pcp003_odBoxOk 1
      ⟨319, 320, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_69 :
    pcp003_odBoxOk 1
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_70 :
    pcp003_odBoxOk 1
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_71 :
    pcp003_odBoxOk 1
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_72 :
    pcp003_odBoxOk 1
      ⟨323, 324, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_73 :
    pcp003_odBoxOk 1
      ⟨324, 325, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_74 :
    pcp003_odBoxOk 1
      ⟨325, 326, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_75 :
    pcp003_odBoxOk 1
      ⟨326, 327, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_76 :
    pcp003_odBoxOk 1
      ⟨327, 329, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_77 :
    pcp003_odBoxOk 1
      ⟨329, 331, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_78 :
    pcp003_odBoxOk 1
      ⟨331, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_79 :
    pcp003_odBoxOk 1
      ⟨333, 335, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_80 :
    pcp003_odBoxOk 1
      ⟨335, 337, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_81 :
    pcp003_odBoxOk 1
      ⟨337, 339, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_82 :
    pcp003_odBoxOk 1
      ⟨339, 341, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_83 :
    pcp003_odBoxOk 1
      ⟨341, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_84 :
    pcp003_odBoxOk 1
      ⟨343, 347, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_85 :
    pcp003_odBoxOk 1
      ⟨347, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_86 :
    pcp003_odBoxOk 1
      ⟨351, 355, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_87 :
    pcp003_odBoxOk 1
      ⟨355, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_88 :
    pcp003_odBoxOk 1
      ⟨359, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_89 :
    pcp003_odBoxOk 1
      ⟨363, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_90 :
    pcp003_odBoxOk 1
      ⟨367, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_91 :
    pcp003_odBoxOk 1
      ⟨371, 375, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_92 :
    pcp003_odBoxOk 1
      ⟨375, 379, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_93 :
    pcp003_odBoxOk 1
      ⟨379, 383, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_94 :
    pcp003_odBoxOk 1
      ⟨383, 391, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_95 :
    pcp003_odBoxOk 1
      ⟨391, 399, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_96 :
    pcp003_odBoxOk 1
      ⟨399, 407, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_97 :
    pcp003_odBoxOk 1
      ⟨407, 415, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_98 :
    pcp003_odBoxOk 1
      ⟨415, 423, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_99 :
    pcp003_odBoxOk 1
      ⟨423, 431, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_100 :
    pcp003_odBoxOk 1
      ⟨431, 439, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_101 :
    pcp003_odBoxOk 1
      ⟨439, 447, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_102 :
    pcp003_odBoxOk 1
      ⟨447, 455, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_103 :
    pcp003_odBoxOk 1
      ⟨455, 463, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_104 :
    pcp003_odBoxOk 1
      ⟨463, 471, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_105 :
    pcp003_odBoxOk 1
      ⟨471, 479, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_106 :
    pcp003_odBoxOk 1
      ⟨479, 487, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_107 :
    pcp003_odBoxOk 1
      ⟨487, 503, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_108 :
    pcp003_odBoxOk 1
      ⟨503, 519, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_109 :
    pcp003_odBoxOk 1
      ⟨519, 535, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_110 :
    pcp003_odBoxOk 1
      ⟨535, 551, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_111 :
    pcp003_odBoxOk 1
      ⟨551, 567, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_112 :
    pcp003_odBoxOk 1
      ⟨567, 583, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_113 :
    pcp003_odBoxOk 1
      ⟨583, 599, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_114 :
    pcp003_odBoxOk 1
      ⟨599, 615, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_115 :
    pcp003_odBoxOk 1
      ⟨615, 631, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_116 :
    pcp003_odBoxOk 1
      ⟨631, 647, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_117 :
    pcp003_odBoxOk 1
      ⟨647, 663, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_118 :
    pcp003_odBoxOk 1
      ⟨663, 679, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_119 :
    pcp003_odBoxOk 1
      ⟨679, 695, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_120 :
    pcp003_odBoxOk 1
      ⟨695, 711, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_121 :
    pcp003_odBoxOk 1
      ⟨711, 727, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_122 :
    pcp003_odBoxOk 1
      ⟨727, 759, 32, 26, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_123 :
    pcp003_odBoxOk 1
      ⟨759, 791, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_124 :
    pcp003_odBoxOk 1
      ⟨791, 823, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_125 :
    pcp003_odBoxOk 1
      ⟨823, 855, 32, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_126 :
    pcp003_odBoxOk 1
      ⟨855, 887, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_127 :
    pcp003_odBoxOk 1
      ⟨887, 919, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_128 :
    pcp003_odBoxOk 1
      ⟨919, 951, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_129 :
    pcp003_odBoxOk 1
      ⟨951, 983, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_130 :
    pcp003_odBoxOk 1
      ⟨983, 1015, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_131 :
    pcp003_odBoxOk 1
      ⟨1015, 1047, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_132 :
    pcp003_odBoxOk 1
      ⟨1047, 1079, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_133 :
    pcp003_odBoxOk 1
      ⟨1079, 1111, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_134 :
    pcp003_odBoxOk 1
      ⟨1111, 1143, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_135 :
    pcp003_odBoxOk 1
      ⟨1143, 1175, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_136 :
    pcp003_odBoxOk 1
      ⟨1175, 1207, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_137 :
    pcp003_odBoxOk 1
      ⟨1207, 1239, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_138 :
    pcp003_odBoxOk 1
      ⟨1239, 1271, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_139 :
    pcp003_odBoxOk 1
      ⟨1271, 1303, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_140 :
    pcp003_odBoxOk 1
      ⟨1303, 1367, 32, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_141 :
    pcp003_odBoxOk 1
      ⟨1367, 1431, 32, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_142 :
    pcp003_odBoxOk 1
      ⟨2862, 2967, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od1_s0_143 :
    pcp003_odBoxOk 1
      ⟨2967, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp003_od1_s0_boxes_c0 : List OddFastBox :=
  [⟨32, 33, 16, 46, 12, 1, true⟩, ⟨33, 34, 16, 46, 10, 1, true⟩, ⟨34, 35, 16, 46, 10, 1, true⟩,
   ⟨35, 37, 16, 46, 11, 4, true⟩, ⟨37, 39, 16, 46, 10, 1, true⟩, ⟨39, 41, 16, 46, 10, 1, true⟩,
   ⟨41, 42, 16, 46, 8, 1, false⟩, ⟨42, 43, 16, 46, 8, 1, false⟩, ⟨43, 44, 16, 46, 8, 1, false⟩,
   ⟨22, 23, 8, 46, 10, 1, false⟩, ⟨23, 24, 8, 46, 9, 1, false⟩, ⟨24, 25, 8, 45, 9, 1, false⟩,
   ⟨25, 26, 8, 45, 8, 1, false⟩, ⟨26, 27, 8, 45, 8, 1, false⟩, ⟨27, 28, 8, 45, 8, 1, false⟩,
   ⟨28, 29, 8, 45, 8, 1, false⟩, ⟨29, 30, 8, 45, 8, 1, false⟩, ⟨30, 31, 8, 45, 8, 1, false⟩,
   ⟨31, 32, 8, 45, 8, 1, false⟩, ⟨32, 33, 8, 44, 7, 1, false⟩, ⟨33, 34, 8, 44, 7, 1, false⟩,
   ⟨34, 35, 8, 44, 7, 1, false⟩, ⟨35, 36, 8, 44, 7, 1, false⟩, ⟨36, 37, 8, 44, 7, 1, false⟩,
   ⟨37, 38, 8, 44, 7, 1, false⟩, ⟨38, 39, 8, 44, 7, 1, false⟩, ⟨39, 41, 8, 44, 9, 1, false⟩,
   ⟨41, 43, 8, 43, 9, 1, false⟩, ⟨43, 45, 8, 43, 9, 1, false⟩, ⟨45, 47, 8, 43, 9, 1, false⟩,
   ⟨47, 49, 8, 43, 9, 1, false⟩, ⟨49, 51, 8, 42, 9, 1, false⟩, ⟨51, 53, 8, 42, 9, 1, false⟩,
   ⟨53, 55, 8, 42, 9, 1, false⟩, ⟨55, 57, 8, 42, 9, 1, false⟩, ⟨57, 58, 8, 41, 7, 1, false⟩,
   ⟨58, 59, 8, 41, 7, 1, false⟩, ⟨59, 60, 8, 41, 7, 1, false⟩, ⟨60, 61, 8, 41, 7, 1, false⟩,
   ⟨61, 62, 8, 41, 7, 1, false⟩, ⟨62, 63, 8, 41, 7, 1, false⟩, ⟨63, 64, 8, 41, 7, 1, false⟩,
   ⟨64, 65, 8, 40, 7, 1, false⟩, ⟨65, 66, 8, 40, 7, 1, false⟩, ⟨66, 67, 8, 40, 7, 1, false⟩,
   ⟨67, 68, 8, 40, 7, 1, false⟩, ⟨68, 69, 8, 40, 8, 1, false⟩, ⟨69, 70, 8, 40, 8, 1, false⟩,
   ⟨70, 71, 8, 40, 8, 1, false⟩, ⟨71, 72, 8, 40, 8, 1, false⟩, ⟨72, 73, 8, 39, 9, 1, false⟩,
   ⟨146, 147, 16, 39, 7, 1, false⟩, ⟨147, 148, 16, 39, 8, 1, false⟩,
   ⟨148, 149, 16, 39, 8, 1, false⟩, ⟨149, 150, 16, 39, 8, 1, false⟩,
   ⟨150, 151, 16, 39, 8, 1, false⟩, ⟨151, 152, 16, 39, 8, 1, false⟩,
   ⟨152, 153, 16, 39, 9, 1, false⟩, ⟨153, 154, 16, 39, 9, 1, false⟩,
   ⟨154, 155, 16, 39, 10, 1, false⟩]
def pcp003_od1_s0_boxes_c1 : List OddFastBox :=
  [⟨155, 156, 16, 39, 12, 1, false⟩, ⟨312, 313, 32, 39, 9, 1, false⟩,
   ⟨313, 314, 32, 39, 9, 1, false⟩, ⟨314, 315, 32, 39, 9, 1, false⟩,
   ⟨315, 316, 32, 39, 10, 1, false⟩, ⟨316, 317, 32, 39, 10, 1, false⟩,
   ⟨317, 318, 32, 39, 10, 1, false⟩, ⟨318, 319, 32, 39, 10, 1, false⟩,
   ⟨319, 320, 32, 39, 10, 1, false⟩, ⟨320, 321, 32, 38, 10, 1, false⟩,
   ⟨321, 322, 32, 38, 10, 1, false⟩, ⟨322, 323, 32, 38, 10, 1, false⟩,
   ⟨323, 324, 32, 38, 10, 1, false⟩, ⟨324, 325, 32, 38, 9, 1, false⟩,
   ⟨325, 326, 32, 38, 9, 1, false⟩, ⟨326, 327, 32, 38, 9, 1, false⟩,
   ⟨327, 329, 32, 38, 11, 1, false⟩, ⟨329, 331, 32, 38, 10, 1, false⟩,
   ⟨331, 333, 32, 38, 9, 1, false⟩, ⟨333, 335, 32, 38, 8, 1, false⟩,
   ⟨335, 337, 32, 38, 8, 1, false⟩, ⟨337, 339, 32, 38, 8, 1, false⟩,
   ⟨339, 341, 32, 38, 8, 1, false⟩, ⟨341, 343, 32, 38, 7, 1, false⟩,
   ⟨343, 347, 32, 38, 10, 1, false⟩, ⟨347, 351, 32, 38, 8, 1, false⟩,
   ⟨351, 355, 32, 38, 8, 1, false⟩, ⟨355, 359, 32, 37, 7, 1, false⟩,
   ⟨359, 363, 32, 37, 7, 1, false⟩, ⟨363, 367, 32, 37, 7, 1, false⟩,
   ⟨367, 371, 32, 37, 7, 1, false⟩, ⟨371, 375, 32, 37, 6, 1, false⟩,
   ⟨375, 379, 32, 37, 6, 1, false⟩, ⟨379, 383, 32, 37, 6, 1, false⟩,
   ⟨383, 391, 32, 37, 10, 1, false⟩, ⟨391, 399, 32, 36, 7, 1, false⟩,
   ⟨399, 407, 32, 36, 7, 1, false⟩, ⟨407, 415, 32, 36, 6, 1, false⟩,
   ⟨415, 423, 32, 36, 6, 1, false⟩, ⟨423, 431, 32, 35, 6, 1, false⟩,
   ⟨431, 439, 32, 35, 7, 0, false⟩, ⟨439, 447, 32, 35, 6, 0, false⟩,
   ⟨447, 455, 32, 35, 6, 0, false⟩, ⟨455, 463, 32, 34, 5, 0, false⟩,
   ⟨463, 471, 32, 34, 5, 0, false⟩, ⟨471, 479, 32, 34, 5, 0, false⟩,
   ⟨479, 487, 32, 34, 5, 0, false⟩, ⟨487, 503, 32, 33, 8, 1, false⟩,
   ⟨503, 519, 32, 33, 7, 1, false⟩, ⟨519, 535, 32, 32, 6, 0, false⟩,
   ⟨535, 551, 32, 32, 6, 0, false⟩, ⟨551, 567, 32, 31, 5, 0, false⟩,
   ⟨567, 583, 32, 31, 5, 0, false⟩, ⟨583, 599, 32, 30, 5, 0, false⟩,
   ⟨599, 615, 32, 30, 5, 0, false⟩, ⟨615, 631, 32, 29, 5, 0, false⟩,
   ⟨631, 647, 32, 29, 5, 0, false⟩, ⟨647, 663, 32, 28, 5, 0, false⟩,
   ⟨663, 679, 32, 28, 5, 0, false⟩, ⟨679, 695, 32, 27, 4, 0, false⟩]
def pcp003_od1_s0_boxes_c2 : List OddFastBox :=
  [⟨695, 711, 32, 27, 4, 0, false⟩, ⟨711, 727, 32, 26, 4, 0, false⟩,
   ⟨727, 759, 32, 26, 8, 1, false⟩, ⟨759, 791, 32, 25, 6, 0, false⟩,
   ⟨791, 823, 32, 24, 6, 0, false⟩, ⟨823, 855, 32, 23, 6, 0, false⟩,
   ⟨855, 887, 32, 22, 5, 0, false⟩, ⟨887, 919, 32, 21, 5, 0, false⟩,
   ⟨919, 951, 32, 20, 5, 0, false⟩, ⟨951, 983, 32, 19, 5, 0, false⟩,
   ⟨983, 1015, 32, 18, 5, 0, false⟩, ⟨1015, 1047, 32, 17, 5, 0, false⟩,
   ⟨1047, 1079, 32, 16, 5, 0, false⟩, ⟨1079, 1111, 32, 15, 5, 0, false⟩,
   ⟨1111, 1143, 32, 14, 4, 0, false⟩, ⟨1143, 1175, 32, 13, 4, 0, false⟩,
   ⟨1175, 1207, 32, 12, 4, 0, false⟩, ⟨1207, 1239, 32, 11, 4, 0, false⟩,
   ⟨1239, 1271, 32, 10, 4, 0, false⟩, ⟨1271, 1303, 32, 9, 4, 0, false⟩,
   ⟨1303, 1367, 32, 8, 7, 0, false⟩, ⟨1367, 1431, 32, 6, 6, 0, false⟩,
   ⟨2862, 2967, 64, 4, 4, 0, false⟩, ⟨2967, 3072, 64, 2, 2, 0, false⟩]
def pcp003_od1_s0_boxes : List OddFastBox :=
  pcp003_od1_s0_boxes_c0 ++ pcp003_od1_s0_boxes_c1 ++ pcp003_od1_s0_boxes_c2
private theorem pcp003_od1_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp003_pPos pcp003_pNeg pcp003_pPosCol pcp003_pNegCol
      5170 5177 13990 13994 10000 1 48 1 3072 64
      155 16 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp003_pPos pcp003_pNeg pcp003_pPosCol pcp003_pNegCol
      5170 5177 13990 13994 10000 1 48 1 3072 64
      32 16 (pcp003_od1_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_59 <|
  hr
private theorem pcp003_od1_s0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp003_pPos pcp003_pNeg pcp003_pPosCol pcp003_pNegCol
      5170 5177 13990 13994 10000 1 48 1 3072 64
      695 32 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp003_pPos pcp003_pNeg pcp003_pPosCol pcp003_pNegCol
      5170 5177 13990 13994 10000 1 48 1 3072 64
      155 16 (pcp003_od1_s0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_119 <|
  hr
private theorem pcp003_od1_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp003_pPos pcp003_pNeg pcp003_pPosCol pcp003_pNegCol
      5170 5177 13990 13994 10000 1 48 1 3072 64
      695 32 pcp003_od1_s0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od1_s0_143 <|
  checkOddSegFast_nil (by decide)
theorem pcp003_od1_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp003_pPos pcp003_pNeg pcp003_pPosCol pcp003_pNegCol
      5170 5177 13990 13994 10000 1 48 1 3072 64
      32 16 pcp003_od1_s0_boxes = true :=
  pcp003_od1_s0_ok_s0 <|
  pcp003_od1_s0_ok_s1 <|
  pcp003_od1_s0_ok_last

theorem pcp003_od1_s0 :
    OnRect 5170 5177 13990 13994 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp003_alpha 48 1 1
        32 16 3072 64) :=
  pcp003_oddSeg 1 32 16 (by decide) 3072 64 (by decide)
    pcp003_od1_s0_boxes rfl pcp003_od1_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
