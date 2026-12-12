/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A23aCore

/-!
# Mixed Odd Chunk 5 for `[0.516,0.517]x[1.235,1.2375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m8a_23a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_23a_od5_0 :
    m8a_23a_odBoxOk 5
      ⟨48, 49, 8, 42, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_1 :
    m8a_23a_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_2 :
    m8a_23a_odBoxOk 5
      ⟨99, 100, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_3 :
    m8a_23a_odBoxOk 5
      ⟨200, 201, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_4 :
    m8a_23a_odBoxOk 5
      ⟨201, 202, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_5 :
    m8a_23a_odBoxOk 5
      ⟨202, 203, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_6 :
    m8a_23a_odBoxOk 5
      ⟨203, 204, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_7 :
    m8a_23a_odBoxOk 5
      ⟨204, 205, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_8 :
    m8a_23a_odBoxOk 5
      ⟨205, 206, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_9 :
    m8a_23a_odBoxOk 5
      ⟨206, 207, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_10 :
    m8a_23a_odBoxOk 5
      ⟨207, 208, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_11 :
    m8a_23a_odBoxOk 5
      ⟨416, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_12 :
    m8a_23a_odBoxOk 5
      ⟨417, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_13 :
    m8a_23a_odBoxOk 5
      ⟨419, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_14 :
    m8a_23a_odBoxOk 5
      ⟨421, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_15 :
    m8a_23a_odBoxOk 5
      ⟨423, 425, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_16 :
    m8a_23a_odBoxOk 5
      ⟨425, 427, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_17 :
    m8a_23a_odBoxOk 5
      ⟨427, 429, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_18 :
    m8a_23a_odBoxOk 5
      ⟨429, 431, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_19 :
    m8a_23a_odBoxOk 5
      ⟨431, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_20 :
    m8a_23a_odBoxOk 5
      ⟨435, 439, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_21 :
    m8a_23a_odBoxOk 5
      ⟨439, 443, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_22 :
    m8a_23a_odBoxOk 5
      ⟨443, 447, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_23 :
    m8a_23a_odBoxOk 5
      ⟨447, 451, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_24 :
    m8a_23a_odBoxOk 5
      ⟨451, 455, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_25 :
    m8a_23a_odBoxOk 5
      ⟨455, 459, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_26 :
    m8a_23a_odBoxOk 5
      ⟨459, 463, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_27 :
    m8a_23a_odBoxOk 5
      ⟨463, 467, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_28 :
    m8a_23a_odBoxOk 5
      ⟨467, 471, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_29 :
    m8a_23a_odBoxOk 5
      ⟨471, 475, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_30 :
    m8a_23a_odBoxOk 5
      ⟨475, 479, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_31 :
    m8a_23a_odBoxOk 5
      ⟨479, 483, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_32 :
    m8a_23a_odBoxOk 5
      ⟨483, 487, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_33 :
    m8a_23a_odBoxOk 5
      ⟨487, 491, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_34 :
    m8a_23a_odBoxOk 5
      ⟨491, 495, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_35 :
    m8a_23a_odBoxOk 5
      ⟨495, 499, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_36 :
    m8a_23a_odBoxOk 5
      ⟨499, 503, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_37 :
    m8a_23a_odBoxOk 5
      ⟨503, 507, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_38 :
    m8a_23a_odBoxOk 5
      ⟨507, 511, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_39 :
    m8a_23a_odBoxOk 5
      ⟨511, 515, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_40 :
    m8a_23a_odBoxOk 5
      ⟨515, 519, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_41 :
    m8a_23a_odBoxOk 5
      ⟨519, 523, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_42 :
    m8a_23a_odBoxOk 5
      ⟨523, 527, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_43 :
    m8a_23a_odBoxOk 5
      ⟨527, 531, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_44 :
    m8a_23a_odBoxOk 5
      ⟨531, 535, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_45 :
    m8a_23a_odBoxOk 5
      ⟨535, 539, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_46 :
    m8a_23a_odBoxOk 5
      ⟨539, 543, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_47 :
    m8a_23a_odBoxOk 5
      ⟨543, 547, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_48 :
    m8a_23a_odBoxOk 5
      ⟨547, 551, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_49 :
    m8a_23a_odBoxOk 5
      ⟨551, 555, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_50 :
    m8a_23a_odBoxOk 5
      ⟨555, 559, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_51 :
    m8a_23a_odBoxOk 5
      ⟨559, 563, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_52 :
    m8a_23a_odBoxOk 5
      ⟨563, 567, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_53 :
    m8a_23a_odBoxOk 5
      ⟨567, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_54 :
    m8a_23a_odBoxOk 5
      ⟨571, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_55 :
    m8a_23a_odBoxOk 5
      ⟨575, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_56 :
    m8a_23a_odBoxOk 5
      ⟨579, 583, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_57 :
    m8a_23a_odBoxOk 5
      ⟨583, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_58 :
    m8a_23a_odBoxOk 5
      ⟨587, 591, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_59 :
    m8a_23a_odBoxOk 5
      ⟨591, 595, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_60 :
    m8a_23a_odBoxOk 5
      ⟨595, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_61 :
    m8a_23a_odBoxOk 5
      ⟨599, 607, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_62 :
    m8a_23a_odBoxOk 5
      ⟨607, 615, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_63 :
    m8a_23a_odBoxOk 5
      ⟨615, 623, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_64 :
    m8a_23a_odBoxOk 5
      ⟨623, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_65 :
    m8a_23a_odBoxOk 5
      ⟨631, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_66 :
    m8a_23a_odBoxOk 5
      ⟨639, 647, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_67 :
    m8a_23a_odBoxOk 5
      ⟨647, 655, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_68 :
    m8a_23a_odBoxOk 5
      ⟨655, 663, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_69 :
    m8a_23a_odBoxOk 5
      ⟨663, 671, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_70 :
    m8a_23a_odBoxOk 5
      ⟨671, 679, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_71 :
    m8a_23a_odBoxOk 5
      ⟨679, 687, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_72 :
    m8a_23a_odBoxOk 5
      ⟨687, 695, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_73 :
    m8a_23a_odBoxOk 5
      ⟨695, 703, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_74 :
    m8a_23a_odBoxOk 5
      ⟨703, 711, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_75 :
    m8a_23a_odBoxOk 5
      ⟨711, 727, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_76 :
    m8a_23a_odBoxOk 5
      ⟨727, 743, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_77 :
    m8a_23a_odBoxOk 5
      ⟨743, 759, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_78 :
    m8a_23a_odBoxOk 5
      ⟨759, 775, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_79 :
    m8a_23a_odBoxOk 5
      ⟨775, 791, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_80 :
    m8a_23a_odBoxOk 5
      ⟨791, 807, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_81 :
    m8a_23a_odBoxOk 5
      ⟨807, 823, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_82 :
    m8a_23a_odBoxOk 5
      ⟨823, 839, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_83 :
    m8a_23a_odBoxOk 5
      ⟨839, 855, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_84 :
    m8a_23a_odBoxOk 5
      ⟨855, 871, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_85 :
    m8a_23a_odBoxOk 5
      ⟨871, 887, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_86 :
    m8a_23a_odBoxOk 5
      ⟨887, 903, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_87 :
    m8a_23a_odBoxOk 5
      ⟨903, 919, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_88 :
    m8a_23a_odBoxOk 5
      ⟨919, 951, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_89 :
    m8a_23a_odBoxOk 5
      ⟨951, 983, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_90 :
    m8a_23a_odBoxOk 5
      ⟨983, 1015, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_91 :
    m8a_23a_odBoxOk 5
      ⟨1015, 1047, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_92 :
    m8a_23a_odBoxOk 5
      ⟨1047, 1079, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_93 :
    m8a_23a_odBoxOk 5
      ⟨1079, 1111, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_94 :
    m8a_23a_odBoxOk 5
      ⟨1111, 1143, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_95 :
    m8a_23a_odBoxOk 5
      ⟨1143, 1175, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_96 :
    m8a_23a_odBoxOk 5
      ⟨1175, 1207, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_97 :
    m8a_23a_odBoxOk 5
      ⟨1207, 1239, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_98 :
    m8a_23a_odBoxOk 5
      ⟨1239, 1271, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_99 :
    m8a_23a_odBoxOk 5
      ⟨1271, 1303, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_100 :
    m8a_23a_odBoxOk 5
      ⟨1303, 1335, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_101 :
    m8a_23a_odBoxOk 5
      ⟨1335, 1399, 64, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_102 :
    m8a_23a_odBoxOk 5
      ⟨1399, 1463, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_103 :
    m8a_23a_odBoxOk 5
      ⟨1463, 1527, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_104 :
    m8a_23a_odBoxOk 5
      ⟨1527, 1591, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_105 :
    m8a_23a_odBoxOk 5
      ⟨1591, 1655, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_106 :
    m8a_23a_odBoxOk 5
      ⟨1655, 1719, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_107 :
    m8a_23a_odBoxOk 5
      ⟨1719, 1783, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_108 :
    m8a_23a_odBoxOk 5
      ⟨1783, 1847, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_109 :
    m8a_23a_odBoxOk 5
      ⟨1847, 1911, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_110 :
    m8a_23a_odBoxOk 5
      ⟨1911, 1975, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_111 :
    m8a_23a_odBoxOk 5
      ⟨1975, 2039, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_112 :
    m8a_23a_odBoxOk 5
      ⟨2039, 2103, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_113 :
    m8a_23a_odBoxOk 5
      ⟨2103, 2167, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_114 :
    m8a_23a_odBoxOk 5
      ⟨2167, 2231, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_115 :
    m8a_23a_odBoxOk 5
      ⟨2231, 2359, 64, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_116 :
    m8a_23a_odBoxOk 5
      ⟨2359, 2487, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_117 :
    m8a_23a_odBoxOk 5
      ⟨2487, 2615, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_118 :
    m8a_23a_odBoxOk 5
      ⟨2615, 2743, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_119 :
    m8a_23a_odBoxOk 5
      ⟨2743, 2871, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_120 :
    m8a_23a_odBoxOk 5
      ⟨5742, 5943, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_121 :
    m8a_23a_odBoxOk 5
      ⟨5943, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_23a_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_23a_pPos m8a_23a_pNeg m8a_23a_pPosCol m8a_23a_pNegCol
      1032 1034 2470 2475 2000 5
      48 1
      595 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_23a_pPos m8a_23a_pNeg m8a_23a_pPosCol m8a_23a_pNegCol
      1032 1034 2470 2475 2000 5
      48 1
      6 1 (m8a_23a_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_59 <|
  hr
private theorem m8a_23a_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_23a_pPos m8a_23a_pNeg m8a_23a_pPosCol m8a_23a_pNegCol
      1032 1034 2470 2475 2000 5
      48 1
      2871 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_23a_pPos m8a_23a_pNeg m8a_23a_pPosCol m8a_23a_pNegCol
      1032 1034 2470 2475 2000 5
      48 1
      595 64 (m8a_23a_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_119 <|
  hr
private theorem m8a_23a_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_23a_pPos m8a_23a_pNeg m8a_23a_pPosCol m8a_23a_pNegCol
      1032 1034 2470 2475 2000 5
      48 1
      2871 64 m8a_23a_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_23a_od5_121 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8a_23a_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_23a_pPos m8a_23a_pNeg m8a_23a_pPosCol m8a_23a_pNegCol
      1032 1034 2470 2475 2000 5
      48 1
      6 1 m8a_23a_od5_boxes = true :=
  m8a_23a_od5_ok_s0 <|
  m8a_23a_od5_ok_s1 <|
  m8a_23a_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
