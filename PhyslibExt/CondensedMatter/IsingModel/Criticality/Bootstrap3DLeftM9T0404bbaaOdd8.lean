/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0404bbaaCore

/-!
# Mixed Odd Chunk 8 for `[0.51675,0.516875]x[1.39,1.39025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t04_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t04_04bbaa_od8_0 :
    m9t04_04bbaa_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_1 :
    m9t04_04bbaa_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_2 :
    m9t04_04bbaa_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_3 :
    m9t04_04bbaa_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_4 :
    m9t04_04bbaa_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_5 :
    m9t04_04bbaa_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_6 :
    m9t04_04bbaa_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_7 :
    m9t04_04bbaa_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_8 :
    m9t04_04bbaa_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_9 :
    m9t04_04bbaa_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_10 :
    m9t04_04bbaa_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_11 :
    m9t04_04bbaa_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_12 :
    m9t04_04bbaa_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_13 :
    m9t04_04bbaa_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_14 :
    m9t04_04bbaa_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_15 :
    m9t04_04bbaa_odBoxOk 8
      ⟨321, 322, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_16 :
    m9t04_04bbaa_odBoxOk 8
      ⟨644, 645, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_17 :
    m9t04_04bbaa_odBoxOk 8
      ⟨645, 646, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_18 :
    m9t04_04bbaa_odBoxOk 8
      ⟨646, 647, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_19 :
    m9t04_04bbaa_odBoxOk 8
      ⟨647, 648, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_20 :
    m9t04_04bbaa_odBoxOk 8
      ⟨648, 649, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_21 :
    m9t04_04bbaa_odBoxOk 8
      ⟨649, 650, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_22 :
    m9t04_04bbaa_odBoxOk 8
      ⟨650, 651, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_23 :
    m9t04_04bbaa_odBoxOk 8
      ⟨651, 652, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_24 :
    m9t04_04bbaa_odBoxOk 8
      ⟨652, 653, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_25 :
    m9t04_04bbaa_odBoxOk 8
      ⟨653, 654, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_26 :
    m9t04_04bbaa_odBoxOk 8
      ⟨654, 655, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_27 :
    m9t04_04bbaa_odBoxOk 8
      ⟨655, 656, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_28 :
    m9t04_04bbaa_odBoxOk 8
      ⟨328, 329, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_29 :
    m9t04_04bbaa_odBoxOk 8
      ⟨329, 330, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_30 :
    m9t04_04bbaa_odBoxOk 8
      ⟨330, 331, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_31 :
    m9t04_04bbaa_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_32 :
    m9t04_04bbaa_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_33 :
    m9t04_04bbaa_odBoxOk 8
      ⟨333, 334, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_34 :
    m9t04_04bbaa_odBoxOk 8
      ⟨334, 335, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_35 :
    m9t04_04bbaa_odBoxOk 8
      ⟨335, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_36 :
    m9t04_04bbaa_odBoxOk 8
      ⟨337, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_37 :
    m9t04_04bbaa_odBoxOk 8
      ⟨339, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_38 :
    m9t04_04bbaa_odBoxOk 8
      ⟨341, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_39 :
    m9t04_04bbaa_odBoxOk 8
      ⟨343, 345, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_40 :
    m9t04_04bbaa_odBoxOk 8
      ⟨345, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_41 :
    m9t04_04bbaa_odBoxOk 8
      ⟨347, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_42 :
    m9t04_04bbaa_odBoxOk 8
      ⟨349, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_43 :
    m9t04_04bbaa_odBoxOk 8
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_44 :
    m9t04_04bbaa_odBoxOk 8
      ⟨353, 355, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_45 :
    m9t04_04bbaa_odBoxOk 8
      ⟨355, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_46 :
    m9t04_04bbaa_odBoxOk 8
      ⟨357, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_47 :
    m9t04_04bbaa_odBoxOk 8
      ⟨359, 363, 32, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_48 :
    m9t04_04bbaa_odBoxOk 8
      ⟨363, 367, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_49 :
    m9t04_04bbaa_odBoxOk 8
      ⟨367, 371, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_50 :
    m9t04_04bbaa_odBoxOk 8
      ⟨371, 375, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_51 :
    m9t04_04bbaa_odBoxOk 8
      ⟨375, 379, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_52 :
    m9t04_04bbaa_odBoxOk 8
      ⟨379, 383, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_53 :
    m9t04_04bbaa_odBoxOk 8
      ⟨383, 387, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_54 :
    m9t04_04bbaa_odBoxOk 8
      ⟨387, 391, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_55 :
    m9t04_04bbaa_odBoxOk 8
      ⟨391, 395, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_56 :
    m9t04_04bbaa_odBoxOk 8
      ⟨395, 399, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_57 :
    m9t04_04bbaa_odBoxOk 8
      ⟨399, 403, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_58 :
    m9t04_04bbaa_odBoxOk 8
      ⟨403, 407, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_59 :
    m9t04_04bbaa_odBoxOk 8
      ⟨407, 411, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_60 :
    m9t04_04bbaa_odBoxOk 8
      ⟨411, 415, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_61 :
    m9t04_04bbaa_odBoxOk 8
      ⟨415, 419, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_62 :
    m9t04_04bbaa_odBoxOk 8
      ⟨419, 423, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_63 :
    m9t04_04bbaa_odBoxOk 8
      ⟨423, 427, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_64 :
    m9t04_04bbaa_odBoxOk 8
      ⟨427, 431, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_65 :
    m9t04_04bbaa_odBoxOk 8
      ⟨431, 435, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_66 :
    m9t04_04bbaa_odBoxOk 8
      ⟨435, 439, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_67 :
    m9t04_04bbaa_odBoxOk 8
      ⟨439, 443, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_68 :
    m9t04_04bbaa_odBoxOk 8
      ⟨443, 447, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_69 :
    m9t04_04bbaa_odBoxOk 8
      ⟨447, 455, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_70 :
    m9t04_04bbaa_odBoxOk 8
      ⟨455, 463, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_71 :
    m9t04_04bbaa_odBoxOk 8
      ⟨463, 471, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_72 :
    m9t04_04bbaa_odBoxOk 8
      ⟨471, 479, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_73 :
    m9t04_04bbaa_odBoxOk 8
      ⟨479, 487, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_74 :
    m9t04_04bbaa_odBoxOk 8
      ⟨487, 495, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_75 :
    m9t04_04bbaa_odBoxOk 8
      ⟨495, 503, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_76 :
    m9t04_04bbaa_odBoxOk 8
      ⟨503, 511, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_77 :
    m9t04_04bbaa_odBoxOk 8
      ⟨511, 519, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_78 :
    m9t04_04bbaa_odBoxOk 8
      ⟨519, 527, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_79 :
    m9t04_04bbaa_odBoxOk 8
      ⟨527, 535, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_80 :
    m9t04_04bbaa_odBoxOk 8
      ⟨535, 543, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_81 :
    m9t04_04bbaa_odBoxOk 8
      ⟨543, 551, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_82 :
    m9t04_04bbaa_odBoxOk 8
      ⟨551, 567, 32, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_83 :
    m9t04_04bbaa_odBoxOk 8
      ⟨567, 583, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_84 :
    m9t04_04bbaa_odBoxOk 8
      ⟨583, 599, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_85 :
    m9t04_04bbaa_odBoxOk 8
      ⟨599, 615, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_86 :
    m9t04_04bbaa_odBoxOk 8
      ⟨615, 631, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_87 :
    m9t04_04bbaa_odBoxOk 8
      ⟨631, 647, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_88 :
    m9t04_04bbaa_odBoxOk 8
      ⟨647, 663, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_89 :
    m9t04_04bbaa_odBoxOk 8
      ⟨663, 679, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_90 :
    m9t04_04bbaa_odBoxOk 8
      ⟨679, 695, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_91 :
    m9t04_04bbaa_odBoxOk 8
      ⟨695, 711, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_92 :
    m9t04_04bbaa_odBoxOk 8
      ⟨711, 727, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_93 :
    m9t04_04bbaa_odBoxOk 8
      ⟨727, 743, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_94 :
    m9t04_04bbaa_odBoxOk 8
      ⟨743, 759, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_95 :
    m9t04_04bbaa_odBoxOk 8
      ⟨759, 791, 32, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_96 :
    m9t04_04bbaa_odBoxOk 8
      ⟨791, 823, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_97 :
    m9t04_04bbaa_odBoxOk 8
      ⟨823, 855, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_98 :
    m9t04_04bbaa_odBoxOk 8
      ⟨855, 887, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_99 :
    m9t04_04bbaa_odBoxOk 8
      ⟨887, 919, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_100 :
    m9t04_04bbaa_odBoxOk 8
      ⟨919, 951, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_101 :
    m9t04_04bbaa_odBoxOk 8
      ⟨951, 983, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_102 :
    m9t04_04bbaa_odBoxOk 8
      ⟨983, 1015, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_103 :
    m9t04_04bbaa_odBoxOk 8
      ⟨1015, 1047, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_104 :
    m9t04_04bbaa_odBoxOk 8
      ⟨1047, 1079, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_105 :
    m9t04_04bbaa_odBoxOk 8
      ⟨1079, 1111, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_106 :
    m9t04_04bbaa_odBoxOk 8
      ⟨1111, 1143, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_107 :
    m9t04_04bbaa_odBoxOk 8
      ⟨1143, 1175, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_108 :
    m9t04_04bbaa_odBoxOk 8
      ⟨1175, 1207, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_109 :
    m9t04_04bbaa_odBoxOk 8
      ⟨1207, 1271, 32, 11, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_110 :
    m9t04_04bbaa_odBoxOk 8
      ⟨1271, 1335, 32, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_111 :
    m9t04_04bbaa_odBoxOk 8
      ⟨1335, 1399, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_112 :
    m9t04_04bbaa_odBoxOk 8
      ⟨1399, 1463, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_113 :
    m9t04_04bbaa_odBoxOk 8
      ⟨1463, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_pPos m9t04_04bbaa_pNeg m9t04_04bbaa_pPosCol m9t04_04bbaa_pNegCol
      4134 4135 11120 11122 8000 8
      48 1
      411 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_pPos m9t04_04bbaa_pNeg m9t04_04bbaa_pPosCol m9t04_04bbaa_pNegCol
      4134 4135 11120 11122 8000 8
      48 1
      9 1 (m9t04_04bbaa_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_59 <|
  hr
private theorem m9t04_04bbaa_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_pPos m9t04_04bbaa_pNeg m9t04_04bbaa_pPosCol m9t04_04bbaa_pNegCol
      4134 4135 11120 11122 8000 8
      48 1
      411 32 m9t04_04bbaa_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od8_113 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t04_04bbaa_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_pPos m9t04_04bbaa_pNeg m9t04_04bbaa_pPosCol m9t04_04bbaa_pNegCol
      4134 4135 11120 11122 8000 8
      48 1
      9 1 m9t04_04bbaa_od8_boxes = true :=
  m9t04_04bbaa_od8_ok_s0 <|
  m9t04_04bbaa_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
