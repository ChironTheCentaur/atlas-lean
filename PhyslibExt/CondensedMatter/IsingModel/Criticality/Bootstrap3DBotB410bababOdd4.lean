/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bababCore

/-!
# Mixed Odd Chunk 4 for `[0.517,0.51735]x[1.374375,1.375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b4_10babab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10babab_od4_0 :
    b4_10babab_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_1 :
    b4_10babab_odBoxOk 4
      ⟨81, 82, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_2 :
    b4_10babab_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_3 :
    b4_10babab_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_4 :
    b4_10babab_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_5 :
    b4_10babab_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_6 :
    b4_10babab_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_7 :
    b4_10babab_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_8 :
    b4_10babab_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_9 :
    b4_10babab_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_10 :
    b4_10babab_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_11 :
    b4_10babab_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_12 :
    b4_10babab_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_13 :
    b4_10babab_odBoxOk 4
      ⟨185, 186, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_14 :
    b4_10babab_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_15 :
    b4_10babab_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_16 :
    b4_10babab_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_17 :
    b4_10babab_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_18 :
    b4_10babab_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_19 :
    b4_10babab_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_20 :
    b4_10babab_odBoxOk 4
      ⟨192, 193, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_21 :
    b4_10babab_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_22 :
    b4_10babab_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_23 :
    b4_10babab_odBoxOk 4
      ⟨388, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_24 :
    b4_10babab_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_25 :
    b4_10babab_odBoxOk 4
      ⟨390, 391, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_26 :
    b4_10babab_odBoxOk 4
      ⟨391, 392, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_27 :
    b4_10babab_odBoxOk 4
      ⟨392, 393, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_28 :
    b4_10babab_odBoxOk 4
      ⟨393, 394, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_29 :
    b4_10babab_odBoxOk 4
      ⟨394, 395, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_30 :
    b4_10babab_odBoxOk 4
      ⟨395, 396, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_31 :
    b4_10babab_odBoxOk 4
      ⟨396, 397, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_32 :
    b4_10babab_odBoxOk 4
      ⟨397, 398, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_33 :
    b4_10babab_odBoxOk 4
      ⟨398, 399, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_34 :
    b4_10babab_odBoxOk 4
      ⟨399, 400, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_35 :
    b4_10babab_odBoxOk 4
      ⟨400, 401, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_36 :
    b4_10babab_odBoxOk 4
      ⟨401, 403, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_37 :
    b4_10babab_odBoxOk 4
      ⟨403, 405, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_38 :
    b4_10babab_odBoxOk 4
      ⟨405, 407, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_39 :
    b4_10babab_odBoxOk 4
      ⟨407, 409, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_40 :
    b4_10babab_odBoxOk 4
      ⟨409, 411, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_41 :
    b4_10babab_odBoxOk 4
      ⟨411, 413, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_42 :
    b4_10babab_odBoxOk 4
      ⟨413, 415, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_43 :
    b4_10babab_odBoxOk 4
      ⟨415, 417, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_44 :
    b4_10babab_odBoxOk 4
      ⟨417, 419, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_45 :
    b4_10babab_odBoxOk 4
      ⟨419, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_46 :
    b4_10babab_odBoxOk 4
      ⟨423, 427, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_47 :
    b4_10babab_odBoxOk 4
      ⟨427, 431, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_48 :
    b4_10babab_odBoxOk 4
      ⟨431, 435, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_49 :
    b4_10babab_odBoxOk 4
      ⟨435, 439, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_50 :
    b4_10babab_odBoxOk 4
      ⟨439, 443, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_51 :
    b4_10babab_odBoxOk 4
      ⟨443, 447, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_52 :
    b4_10babab_odBoxOk 4
      ⟨447, 451, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_53 :
    b4_10babab_odBoxOk 4
      ⟨451, 455, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_54 :
    b4_10babab_odBoxOk 4
      ⟨455, 459, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_55 :
    b4_10babab_odBoxOk 4
      ⟨459, 463, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_56 :
    b4_10babab_odBoxOk 4
      ⟨463, 467, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_57 :
    b4_10babab_odBoxOk 4
      ⟨467, 471, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_58 :
    b4_10babab_odBoxOk 4
      ⟨471, 475, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_59 :
    b4_10babab_odBoxOk 4
      ⟨475, 479, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_60 :
    b4_10babab_odBoxOk 4
      ⟨479, 483, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_61 :
    b4_10babab_odBoxOk 4
      ⟨483, 487, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_62 :
    b4_10babab_odBoxOk 4
      ⟨487, 491, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_63 :
    b4_10babab_odBoxOk 4
      ⟨491, 495, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_64 :
    b4_10babab_odBoxOk 4
      ⟨495, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_65 :
    b4_10babab_odBoxOk 4
      ⟨503, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_66 :
    b4_10babab_odBoxOk 4
      ⟨511, 519, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_67 :
    b4_10babab_odBoxOk 4
      ⟨519, 527, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_68 :
    b4_10babab_odBoxOk 4
      ⟨527, 535, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_69 :
    b4_10babab_odBoxOk 4
      ⟨535, 543, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_70 :
    b4_10babab_odBoxOk 4
      ⟨543, 551, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_71 :
    b4_10babab_odBoxOk 4
      ⟨551, 559, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_72 :
    b4_10babab_odBoxOk 4
      ⟨559, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_73 :
    b4_10babab_odBoxOk 4
      ⟨567, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_74 :
    b4_10babab_odBoxOk 4
      ⟨575, 583, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_75 :
    b4_10babab_odBoxOk 4
      ⟨583, 591, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_76 :
    b4_10babab_odBoxOk 4
      ⟨591, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_77 :
    b4_10babab_odBoxOk 4
      ⟨599, 607, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_78 :
    b4_10babab_odBoxOk 4
      ⟨607, 615, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_79 :
    b4_10babab_odBoxOk 4
      ⟨615, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_80 :
    b4_10babab_odBoxOk 4
      ⟨623, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_81 :
    b4_10babab_odBoxOk 4
      ⟨631, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_82 :
    b4_10babab_odBoxOk 4
      ⟨639, 647, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_83 :
    b4_10babab_odBoxOk 4
      ⟨647, 655, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_84 :
    b4_10babab_odBoxOk 4
      ⟨655, 663, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_85 :
    b4_10babab_odBoxOk 4
      ⟨663, 671, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_86 :
    b4_10babab_odBoxOk 4
      ⟨671, 679, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_87 :
    b4_10babab_odBoxOk 4
      ⟨679, 687, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_88 :
    b4_10babab_odBoxOk 4
      ⟨687, 695, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_89 :
    b4_10babab_odBoxOk 4
      ⟨695, 703, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_90 :
    b4_10babab_odBoxOk 4
      ⟨703, 711, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_91 :
    b4_10babab_odBoxOk 4
      ⟨711, 719, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_92 :
    b4_10babab_odBoxOk 4
      ⟨719, 727, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_93 :
    b4_10babab_odBoxOk 4
      ⟨727, 735, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_94 :
    b4_10babab_odBoxOk 4
      ⟨735, 743, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_95 :
    b4_10babab_odBoxOk 4
      ⟨743, 751, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_96 :
    b4_10babab_odBoxOk 4
      ⟨751, 759, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_97 :
    b4_10babab_odBoxOk 4
      ⟨759, 767, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_98 :
    b4_10babab_odBoxOk 4
      ⟨767, 783, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_99 :
    b4_10babab_odBoxOk 4
      ⟨783, 799, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_100 :
    b4_10babab_odBoxOk 4
      ⟨799, 815, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_101 :
    b4_10babab_odBoxOk 4
      ⟨815, 831, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_102 :
    b4_10babab_odBoxOk 4
      ⟨831, 847, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_103 :
    b4_10babab_odBoxOk 4
      ⟨847, 863, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_104 :
    b4_10babab_odBoxOk 4
      ⟨863, 879, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_105 :
    b4_10babab_odBoxOk 4
      ⟨879, 895, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_106 :
    b4_10babab_odBoxOk 4
      ⟨895, 911, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_107 :
    b4_10babab_odBoxOk 4
      ⟨911, 927, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_108 :
    b4_10babab_odBoxOk 4
      ⟨927, 943, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_109 :
    b4_10babab_odBoxOk 4
      ⟨943, 959, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_110 :
    b4_10babab_odBoxOk 4
      ⟨959, 975, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_111 :
    b4_10babab_odBoxOk 4
      ⟨975, 991, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_112 :
    b4_10babab_odBoxOk 4
      ⟨991, 1007, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_113 :
    b4_10babab_odBoxOk 4
      ⟨1007, 1023, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_114 :
    b4_10babab_odBoxOk 4
      ⟨1023, 1039, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_115 :
    b4_10babab_odBoxOk 4
      ⟨1039, 1055, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_116 :
    b4_10babab_odBoxOk 4
      ⟨1055, 1087, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_117 :
    b4_10babab_odBoxOk 4
      ⟨1087, 1119, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_118 :
    b4_10babab_odBoxOk 4
      ⟨1119, 1151, 64, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_119 :
    b4_10babab_odBoxOk 4
      ⟨1151, 1183, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_120 :
    b4_10babab_odBoxOk 4
      ⟨1183, 1215, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_121 :
    b4_10babab_odBoxOk 4
      ⟨1215, 1247, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_122 :
    b4_10babab_odBoxOk 4
      ⟨1247, 1279, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_123 :
    b4_10babab_odBoxOk 4
      ⟨1279, 1311, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_124 :
    b4_10babab_odBoxOk 4
      ⟨1311, 1343, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_125 :
    b4_10babab_odBoxOk 4
      ⟨1343, 1375, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_126 :
    b4_10babab_odBoxOk 4
      ⟨1375, 1407, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_127 :
    b4_10babab_odBoxOk 4
      ⟨1407, 1439, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_128 :
    b4_10babab_odBoxOk 4
      ⟨1439, 1471, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_129 :
    b4_10babab_odBoxOk 4
      ⟨1471, 1503, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_130 :
    b4_10babab_odBoxOk 4
      ⟨1503, 1535, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_131 :
    b4_10babab_odBoxOk 4
      ⟨1535, 1567, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_132 :
    b4_10babab_odBoxOk 4
      ⟨1567, 1631, 64, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_133 :
    b4_10babab_odBoxOk 4
      ⟨1631, 1695, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_134 :
    b4_10babab_odBoxOk 4
      ⟨1695, 1759, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_135 :
    b4_10babab_odBoxOk 4
      ⟨1759, 1823, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_136 :
    b4_10babab_odBoxOk 4
      ⟨1823, 1887, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_137 :
    b4_10babab_odBoxOk 4
      ⟨1887, 1951, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_138 :
    b4_10babab_odBoxOk 4
      ⟨1951, 2015, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_139 :
    b4_10babab_odBoxOk 4
      ⟨2015, 2079, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_140 :
    b4_10babab_odBoxOk 4
      ⟨2079, 2143, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_141 :
    b4_10babab_odBoxOk 4
      ⟨2143, 2207, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_142 :
    b4_10babab_odBoxOk 4
      ⟨2207, 2271, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_143 :
    b4_10babab_odBoxOk 4
      ⟨2271, 2335, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_144 :
    b4_10babab_odBoxOk 4
      ⟨2335, 2399, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_145 :
    b4_10babab_odBoxOk 4
      ⟨2399, 2463, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_146 :
    b4_10babab_odBoxOk 4
      ⟨2463, 2527, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_147 :
    b4_10babab_odBoxOk 4
      ⟨2527, 2591, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_148 :
    b4_10babab_odBoxOk 4
      ⟨2591, 2719, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_149 :
    b4_10babab_odBoxOk 4
      ⟨2719, 2847, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_150 :
    b4_10babab_odBoxOk 4
      ⟨5694, 5919, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_151 :
    b4_10babab_odBoxOk 4
      ⟨5919, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 4
      48 1
      479 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 4
      48 1
      5 1 (b4_10babab_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_59 <|
  hr
private theorem b4_10babab_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 4
      48 1
      1183 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 4
      48 1
      479 64 (b4_10babab_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_119 <|
  hr
private theorem b4_10babab_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 4
      48 1
      1183 64 b4_10babab_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od4_151 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_10babab_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 4
      48 1
      5 1 b4_10babab_od4_boxes = true :=
  b4_10babab_od4_ok_s0 <|
  b4_10babab_od4_ok_s1 <|
  b4_10babab_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
