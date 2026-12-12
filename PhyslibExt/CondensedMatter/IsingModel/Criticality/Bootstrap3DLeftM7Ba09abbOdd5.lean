/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba09abbCore

/-!
# Mixed Odd Chunk 5 for `[0.51425,0.515]x[1.29125,1.2925]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m7ba_09abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_09abb_od5_0 :
    m7ba_09abb_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_1 :
    m7ba_09abb_odBoxOk 5
      ⟨97, 98, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_2 :
    m7ba_09abb_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_3 :
    m7ba_09abb_odBoxOk 5
      ⟨99, 100, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_4 :
    m7ba_09abb_odBoxOk 5
      ⟨200, 201, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_5 :
    m7ba_09abb_odBoxOk 5
      ⟨201, 202, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_6 :
    m7ba_09abb_odBoxOk 5
      ⟨202, 203, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_7 :
    m7ba_09abb_odBoxOk 5
      ⟨203, 204, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_8 :
    m7ba_09abb_odBoxOk 5
      ⟨408, 409, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_9 :
    m7ba_09abb_odBoxOk 5
      ⟨409, 410, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_10 :
    m7ba_09abb_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_11 :
    m7ba_09abb_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_12 :
    m7ba_09abb_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_13 :
    m7ba_09abb_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_14 :
    m7ba_09abb_odBoxOk 5
      ⟨414, 415, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_15 :
    m7ba_09abb_odBoxOk 5
      ⟨415, 416, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_16 :
    m7ba_09abb_odBoxOk 5
      ⟨416, 417, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_17 :
    m7ba_09abb_odBoxOk 5
      ⟨417, 418, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_18 :
    m7ba_09abb_odBoxOk 5
      ⟨418, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_19 :
    m7ba_09abb_odBoxOk 5
      ⟨419, 420, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_20 :
    m7ba_09abb_odBoxOk 5
      ⟨420, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_21 :
    m7ba_09abb_odBoxOk 5
      ⟨421, 422, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_22 :
    m7ba_09abb_odBoxOk 5
      ⟨422, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_23 :
    m7ba_09abb_odBoxOk 5
      ⟨423, 424, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_24 :
    m7ba_09abb_odBoxOk 5
      ⟨424, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_25 :
    m7ba_09abb_odBoxOk 5
      ⟨425, 426, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_26 :
    m7ba_09abb_odBoxOk 5
      ⟨426, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_27 :
    m7ba_09abb_odBoxOk 5
      ⟨427, 428, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_28 :
    m7ba_09abb_odBoxOk 5
      ⟨428, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_29 :
    m7ba_09abb_odBoxOk 5
      ⟨429, 430, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_30 :
    m7ba_09abb_odBoxOk 5
      ⟨430, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_31 :
    m7ba_09abb_odBoxOk 5
      ⟨431, 433, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_32 :
    m7ba_09abb_odBoxOk 5
      ⟨433, 435, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_33 :
    m7ba_09abb_odBoxOk 5
      ⟨435, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_34 :
    m7ba_09abb_odBoxOk 5
      ⟨437, 439, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_35 :
    m7ba_09abb_odBoxOk 5
      ⟨439, 441, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_36 :
    m7ba_09abb_odBoxOk 5
      ⟨441, 443, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_37 :
    m7ba_09abb_odBoxOk 5
      ⟨443, 445, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_38 :
    m7ba_09abb_odBoxOk 5
      ⟨445, 447, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_39 :
    m7ba_09abb_odBoxOk 5
      ⟨447, 449, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_40 :
    m7ba_09abb_odBoxOk 5
      ⟨449, 451, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_41 :
    m7ba_09abb_odBoxOk 5
      ⟨451, 453, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_42 :
    m7ba_09abb_odBoxOk 5
      ⟨453, 455, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_43 :
    m7ba_09abb_odBoxOk 5
      ⟨455, 457, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_44 :
    m7ba_09abb_odBoxOk 5
      ⟨457, 459, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_45 :
    m7ba_09abb_odBoxOk 5
      ⟨459, 461, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_46 :
    m7ba_09abb_odBoxOk 5
      ⟨461, 463, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_47 :
    m7ba_09abb_odBoxOk 5
      ⟨463, 465, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_48 :
    m7ba_09abb_odBoxOk 5
      ⟨465, 467, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_49 :
    m7ba_09abb_odBoxOk 5
      ⟨467, 469, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_50 :
    m7ba_09abb_odBoxOk 5
      ⟨469, 471, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_51 :
    m7ba_09abb_odBoxOk 5
      ⟨471, 475, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_52 :
    m7ba_09abb_odBoxOk 5
      ⟨475, 479, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_53 :
    m7ba_09abb_odBoxOk 5
      ⟨479, 483, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_54 :
    m7ba_09abb_odBoxOk 5
      ⟨483, 487, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_55 :
    m7ba_09abb_odBoxOk 5
      ⟨487, 491, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_56 :
    m7ba_09abb_odBoxOk 5
      ⟨491, 495, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_57 :
    m7ba_09abb_odBoxOk 5
      ⟨495, 499, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_58 :
    m7ba_09abb_odBoxOk 5
      ⟨499, 503, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_59 :
    m7ba_09abb_odBoxOk 5
      ⟨503, 507, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_60 :
    m7ba_09abb_odBoxOk 5
      ⟨507, 511, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_61 :
    m7ba_09abb_odBoxOk 5
      ⟨511, 519, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_62 :
    m7ba_09abb_odBoxOk 5
      ⟨519, 527, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_63 :
    m7ba_09abb_odBoxOk 5
      ⟨527, 535, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_64 :
    m7ba_09abb_odBoxOk 5
      ⟨535, 543, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_65 :
    m7ba_09abb_odBoxOk 5
      ⟨543, 551, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_66 :
    m7ba_09abb_odBoxOk 5
      ⟨551, 559, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_67 :
    m7ba_09abb_odBoxOk 5
      ⟨559, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_68 :
    m7ba_09abb_odBoxOk 5
      ⟨567, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_69 :
    m7ba_09abb_odBoxOk 5
      ⟨575, 583, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_70 :
    m7ba_09abb_odBoxOk 5
      ⟨583, 591, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_71 :
    m7ba_09abb_odBoxOk 5
      ⟨591, 599, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_72 :
    m7ba_09abb_odBoxOk 5
      ⟨599, 615, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_73 :
    m7ba_09abb_odBoxOk 5
      ⟨615, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_74 :
    m7ba_09abb_odBoxOk 5
      ⟨631, 647, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_75 :
    m7ba_09abb_odBoxOk 5
      ⟨647, 663, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_76 :
    m7ba_09abb_odBoxOk 5
      ⟨663, 679, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_77 :
    m7ba_09abb_odBoxOk 5
      ⟨679, 695, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_78 :
    m7ba_09abb_odBoxOk 5
      ⟨695, 711, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_79 :
    m7ba_09abb_odBoxOk 5
      ⟨711, 727, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_80 :
    m7ba_09abb_odBoxOk 5
      ⟨727, 743, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_81 :
    m7ba_09abb_odBoxOk 5
      ⟨743, 759, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_82 :
    m7ba_09abb_odBoxOk 5
      ⟨759, 775, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_83 :
    m7ba_09abb_odBoxOk 5
      ⟨775, 791, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_84 :
    m7ba_09abb_odBoxOk 5
      ⟨791, 807, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_85 :
    m7ba_09abb_odBoxOk 5
      ⟨807, 823, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_86 :
    m7ba_09abb_odBoxOk 5
      ⟨823, 855, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_87 :
    m7ba_09abb_odBoxOk 5
      ⟨855, 887, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_88 :
    m7ba_09abb_odBoxOk 5
      ⟨887, 919, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_89 :
    m7ba_09abb_odBoxOk 5
      ⟨919, 951, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_90 :
    m7ba_09abb_odBoxOk 5
      ⟨951, 983, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_91 :
    m7ba_09abb_odBoxOk 5
      ⟨983, 1015, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_92 :
    m7ba_09abb_odBoxOk 5
      ⟨1015, 1047, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_93 :
    m7ba_09abb_odBoxOk 5
      ⟨1047, 1079, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_94 :
    m7ba_09abb_odBoxOk 5
      ⟨1079, 1111, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_95 :
    m7ba_09abb_odBoxOk 5
      ⟨1111, 1143, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_96 :
    m7ba_09abb_odBoxOk 5
      ⟨1143, 1175, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_97 :
    m7ba_09abb_odBoxOk 5
      ⟨1175, 1207, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_98 :
    m7ba_09abb_odBoxOk 5
      ⟨1207, 1239, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_99 :
    m7ba_09abb_odBoxOk 5
      ⟨1239, 1271, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_100 :
    m7ba_09abb_odBoxOk 5
      ⟨1271, 1335, 64, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_101 :
    m7ba_09abb_odBoxOk 5
      ⟨1335, 1399, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_102 :
    m7ba_09abb_odBoxOk 5
      ⟨1399, 1463, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_103 :
    m7ba_09abb_odBoxOk 5
      ⟨1463, 1527, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_104 :
    m7ba_09abb_odBoxOk 5
      ⟨1527, 1591, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_105 :
    m7ba_09abb_odBoxOk 5
      ⟨1591, 1655, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_106 :
    m7ba_09abb_odBoxOk 5
      ⟨1655, 1719, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_107 :
    m7ba_09abb_odBoxOk 5
      ⟨1719, 1783, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_108 :
    m7ba_09abb_odBoxOk 5
      ⟨1783, 1847, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_109 :
    m7ba_09abb_odBoxOk 5
      ⟨1847, 1911, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_110 :
    m7ba_09abb_odBoxOk 5
      ⟨1911, 1975, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_111 :
    m7ba_09abb_odBoxOk 5
      ⟨1975, 2039, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_112 :
    m7ba_09abb_odBoxOk 5
      ⟨2039, 2167, 64, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_113 :
    m7ba_09abb_odBoxOk 5
      ⟨2167, 2295, 64, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_114 :
    m7ba_09abb_odBoxOk 5
      ⟨2295, 2423, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_115 :
    m7ba_09abb_odBoxOk 5
      ⟨2423, 2551, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_116 :
    m7ba_09abb_odBoxOk 5
      ⟨2551, 2679, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_117 :
    m7ba_09abb_odBoxOk 5
      ⟨2679, 2807, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_118 :
    m7ba_09abb_odBoxOk 5
      ⟨2807, 2935, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_119 :
    m7ba_09abb_odBoxOk 5
      ⟨2935, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09abb_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09abb_pPos m7ba_09abb_pNeg m7ba_09abb_pPosCol m7ba_09abb_pNegCol
      2057 2060 5165 5170 4000 5
      48 1
      507 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09abb_pPos m7ba_09abb_pNeg m7ba_09abb_pPosCol m7ba_09abb_pNegCol
      2057 2060 5165 5170 4000 5
      48 1
      6 1 (m7ba_09abb_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_59 <|
  hr
private theorem m7ba_09abb_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09abb_pPos m7ba_09abb_pNeg m7ba_09abb_pPosCol m7ba_09abb_pNegCol
      2057 2060 5165 5170 4000 5
      48 1
      507 64 m7ba_09abb_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09abb_od5_119 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_09abb_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09abb_pPos m7ba_09abb_pNeg m7ba_09abb_pPosCol m7ba_09abb_pNegCol
      2057 2060 5165 5170 4000 5
      48 1
      6 1 m7ba_09abb_od5_boxes = true :=
  m7ba_09abb_od5_ok_s0 <|
  m7ba_09abb_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
