/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA00aCore

/-!
# Mixed Odd Chunk 5 for `[0.515,0.5155]x[1.3725,1.374062]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9aba_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aba_00a_od5_0 :
    m9aba_00a_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_1 :
    m9aba_00a_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_2 :
    m9aba_00a_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_3 :
    m9aba_00a_odBoxOk 5
      ⟨197, 198, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_4 :
    m9aba_00a_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_5 :
    m9aba_00a_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_6 :
    m9aba_00a_odBoxOk 5
      ⟨200, 201, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_7 :
    m9aba_00a_odBoxOk 5
      ⟨402, 403, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_8 :
    m9aba_00a_odBoxOk 5
      ⟨403, 404, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_9 :
    m9aba_00a_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_10 :
    m9aba_00a_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_11 :
    m9aba_00a_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_12 :
    m9aba_00a_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_13 :
    m9aba_00a_odBoxOk 5
      ⟨408, 409, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_14 :
    m9aba_00a_odBoxOk 5
      ⟨409, 410, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_15 :
    m9aba_00a_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_16 :
    m9aba_00a_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_17 :
    m9aba_00a_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_18 :
    m9aba_00a_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_19 :
    m9aba_00a_odBoxOk 5
      ⟨414, 415, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_20 :
    m9aba_00a_odBoxOk 5
      ⟨415, 416, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_21 :
    m9aba_00a_odBoxOk 5
      ⟨416, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_22 :
    m9aba_00a_odBoxOk 5
      ⟨417, 418, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_23 :
    m9aba_00a_odBoxOk 5
      ⟨418, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_24 :
    m9aba_00a_odBoxOk 5
      ⟨419, 420, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_25 :
    m9aba_00a_odBoxOk 5
      ⟨420, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_26 :
    m9aba_00a_odBoxOk 5
      ⟨421, 422, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_27 :
    m9aba_00a_odBoxOk 5
      ⟨422, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_28 :
    m9aba_00a_odBoxOk 5
      ⟨423, 424, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_29 :
    m9aba_00a_odBoxOk 5
      ⟨424, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_30 :
    m9aba_00a_odBoxOk 5
      ⟨425, 426, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_31 :
    m9aba_00a_odBoxOk 5
      ⟨426, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_32 :
    m9aba_00a_odBoxOk 5
      ⟨427, 428, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_33 :
    m9aba_00a_odBoxOk 5
      ⟨428, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_34 :
    m9aba_00a_odBoxOk 5
      ⟨429, 430, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_35 :
    m9aba_00a_odBoxOk 5
      ⟨430, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_36 :
    m9aba_00a_odBoxOk 5
      ⟨431, 432, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_37 :
    m9aba_00a_odBoxOk 5
      ⟨432, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_38 :
    m9aba_00a_odBoxOk 5
      ⟨433, 434, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_39 :
    m9aba_00a_odBoxOk 5
      ⟨434, 435, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_40 :
    m9aba_00a_odBoxOk 5
      ⟨435, 436, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_41 :
    m9aba_00a_odBoxOk 5
      ⟨436, 437, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_42 :
    m9aba_00a_odBoxOk 5
      ⟨437, 438, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_43 :
    m9aba_00a_odBoxOk 5
      ⟨438, 439, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_44 :
    m9aba_00a_odBoxOk 5
      ⟨439, 440, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_45 :
    m9aba_00a_odBoxOk 5
      ⟨440, 441, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_46 :
    m9aba_00a_odBoxOk 5
      ⟨441, 442, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_47 :
    m9aba_00a_odBoxOk 5
      ⟨442, 443, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_48 :
    m9aba_00a_odBoxOk 5
      ⟨443, 444, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_49 :
    m9aba_00a_odBoxOk 5
      ⟨444, 445, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_50 :
    m9aba_00a_odBoxOk 5
      ⟨445, 446, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_51 :
    m9aba_00a_odBoxOk 5
      ⟨446, 447, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_52 :
    m9aba_00a_odBoxOk 5
      ⟨447, 448, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_53 :
    m9aba_00a_odBoxOk 5
      ⟨448, 449, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_54 :
    m9aba_00a_odBoxOk 5
      ⟨449, 450, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_55 :
    m9aba_00a_odBoxOk 5
      ⟨450, 451, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_56 :
    m9aba_00a_odBoxOk 5
      ⟨451, 452, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_57 :
    m9aba_00a_odBoxOk 5
      ⟨452, 453, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_58 :
    m9aba_00a_odBoxOk 5
      ⟨453, 454, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_59 :
    m9aba_00a_odBoxOk 5
      ⟨454, 455, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_60 :
    m9aba_00a_odBoxOk 5
      ⟨455, 456, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_61 :
    m9aba_00a_odBoxOk 5
      ⟨456, 457, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_62 :
    m9aba_00a_odBoxOk 5
      ⟨457, 459, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_63 :
    m9aba_00a_odBoxOk 5
      ⟨459, 461, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_64 :
    m9aba_00a_odBoxOk 5
      ⟨461, 463, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_65 :
    m9aba_00a_odBoxOk 5
      ⟨463, 465, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_66 :
    m9aba_00a_odBoxOk 5
      ⟨465, 467, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_67 :
    m9aba_00a_odBoxOk 5
      ⟨467, 469, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_68 :
    m9aba_00a_odBoxOk 5
      ⟨469, 471, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_69 :
    m9aba_00a_odBoxOk 5
      ⟨471, 473, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_70 :
    m9aba_00a_odBoxOk 5
      ⟨473, 475, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_71 :
    m9aba_00a_odBoxOk 5
      ⟨475, 479, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_72 :
    m9aba_00a_odBoxOk 5
      ⟨479, 483, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_73 :
    m9aba_00a_odBoxOk 5
      ⟨483, 487, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_74 :
    m9aba_00a_odBoxOk 5
      ⟨487, 491, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_75 :
    m9aba_00a_odBoxOk 5
      ⟨491, 495, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_76 :
    m9aba_00a_odBoxOk 5
      ⟨495, 499, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_77 :
    m9aba_00a_odBoxOk 5
      ⟨499, 503, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_78 :
    m9aba_00a_odBoxOk 5
      ⟨503, 507, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_79 :
    m9aba_00a_odBoxOk 5
      ⟨507, 511, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_80 :
    m9aba_00a_odBoxOk 5
      ⟨511, 515, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_81 :
    m9aba_00a_odBoxOk 5
      ⟨515, 523, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_82 :
    m9aba_00a_odBoxOk 5
      ⟨523, 531, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_83 :
    m9aba_00a_odBoxOk 5
      ⟨531, 539, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_84 :
    m9aba_00a_odBoxOk 5
      ⟨539, 547, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_85 :
    m9aba_00a_odBoxOk 5
      ⟨547, 555, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_86 :
    m9aba_00a_odBoxOk 5
      ⟨555, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_87 :
    m9aba_00a_odBoxOk 5
      ⟨563, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_88 :
    m9aba_00a_odBoxOk 5
      ⟨571, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_89 :
    m9aba_00a_odBoxOk 5
      ⟨579, 587, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_90 :
    m9aba_00a_odBoxOk 5
      ⟨587, 595, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_91 :
    m9aba_00a_odBoxOk 5
      ⟨595, 603, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_92 :
    m9aba_00a_odBoxOk 5
      ⟨603, 611, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_93 :
    m9aba_00a_odBoxOk 5
      ⟨611, 627, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_94 :
    m9aba_00a_odBoxOk 5
      ⟨627, 643, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_95 :
    m9aba_00a_odBoxOk 5
      ⟨643, 659, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_96 :
    m9aba_00a_odBoxOk 5
      ⟨659, 675, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_97 :
    m9aba_00a_odBoxOk 5
      ⟨675, 691, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_98 :
    m9aba_00a_odBoxOk 5
      ⟨691, 707, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_99 :
    m9aba_00a_odBoxOk 5
      ⟨707, 723, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_100 :
    m9aba_00a_odBoxOk 5
      ⟨723, 739, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_101 :
    m9aba_00a_odBoxOk 5
      ⟨739, 755, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_102 :
    m9aba_00a_odBoxOk 5
      ⟨755, 771, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_103 :
    m9aba_00a_odBoxOk 5
      ⟨771, 787, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_104 :
    m9aba_00a_odBoxOk 5
      ⟨787, 803, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_105 :
    m9aba_00a_odBoxOk 5
      ⟨803, 819, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_106 :
    m9aba_00a_odBoxOk 5
      ⟨819, 835, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_107 :
    m9aba_00a_odBoxOk 5
      ⟨835, 851, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_108 :
    m9aba_00a_odBoxOk 5
      ⟨851, 867, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_109 :
    m9aba_00a_odBoxOk 5
      ⟨867, 883, 64, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_110 :
    m9aba_00a_odBoxOk 5
      ⟨883, 899, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_111 :
    m9aba_00a_odBoxOk 5
      ⟨899, 915, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_112 :
    m9aba_00a_odBoxOk 5
      ⟨915, 931, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_113 :
    m9aba_00a_odBoxOk 5
      ⟨931, 947, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_114 :
    m9aba_00a_odBoxOk 5
      ⟨947, 979, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_115 :
    m9aba_00a_odBoxOk 5
      ⟨979, 1011, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_116 :
    m9aba_00a_odBoxOk 5
      ⟨1011, 1043, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_117 :
    m9aba_00a_odBoxOk 5
      ⟨1043, 1075, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_118 :
    m9aba_00a_odBoxOk 5
      ⟨1075, 1107, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_119 :
    m9aba_00a_odBoxOk 5
      ⟨1107, 1139, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_120 :
    m9aba_00a_odBoxOk 5
      ⟨1139, 1171, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_121 :
    m9aba_00a_odBoxOk 5
      ⟨1171, 1203, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_122 :
    m9aba_00a_odBoxOk 5
      ⟨1203, 1235, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_123 :
    m9aba_00a_odBoxOk 5
      ⟨1235, 1267, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_124 :
    m9aba_00a_odBoxOk 5
      ⟨1267, 1299, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_125 :
    m9aba_00a_odBoxOk 5
      ⟨1299, 1331, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_126 :
    m9aba_00a_odBoxOk 5
      ⟨1331, 1363, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_127 :
    m9aba_00a_odBoxOk 5
      ⟨1363, 1395, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_128 :
    m9aba_00a_odBoxOk 5
      ⟨1395, 1427, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_129 :
    m9aba_00a_odBoxOk 5
      ⟨1427, 1491, 64, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_130 :
    m9aba_00a_odBoxOk 5
      ⟨1491, 1555, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_131 :
    m9aba_00a_odBoxOk 5
      ⟨1555, 1619, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_132 :
    m9aba_00a_odBoxOk 5
      ⟨1619, 1683, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_133 :
    m9aba_00a_odBoxOk 5
      ⟨1683, 1747, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_134 :
    m9aba_00a_odBoxOk 5
      ⟨1747, 1811, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_135 :
    m9aba_00a_odBoxOk 5
      ⟨1811, 1875, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_136 :
    m9aba_00a_odBoxOk 5
      ⟨1875, 1939, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_137 :
    m9aba_00a_odBoxOk 5
      ⟨1939, 2003, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_138 :
    m9aba_00a_odBoxOk 5
      ⟨2003, 2067, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_139 :
    m9aba_00a_odBoxOk 5
      ⟨2067, 2131, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_140 :
    m9aba_00a_odBoxOk 5
      ⟨2131, 2195, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_141 :
    m9aba_00a_odBoxOk 5
      ⟨2195, 2323, 64, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_142 :
    m9aba_00a_odBoxOk 5
      ⟨2323, 2451, 64, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_143 :
    m9aba_00a_odBoxOk 5
      ⟨2451, 2579, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_144 :
    m9aba_00a_odBoxOk 5
      ⟨2579, 2707, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_145 :
    m9aba_00a_odBoxOk 5
      ⟨2707, 2835, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_146 :
    m9aba_00a_odBoxOk 5
      ⟨5670, 5907, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_147 :
    m9aba_00a_odBoxOk 5
      ⟨5907, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_00a_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_00a_pPos m9aba_00a_pNeg m9aba_00a_pPosCol m9aba_00a_pNegCol
      8240 8248 21960 21985 16000 5
      48 1
      455 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_00a_pPos m9aba_00a_pNeg m9aba_00a_pPosCol m9aba_00a_pNegCol
      8240 8248 21960 21985 16000 5
      48 1
      6 1 (m9aba_00a_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_59 <|
  hr
private theorem m9aba_00a_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_00a_pPos m9aba_00a_pNeg m9aba_00a_pPosCol m9aba_00a_pNegCol
      8240 8248 21960 21985 16000 5
      48 1
      1139 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_00a_pPos m9aba_00a_pNeg m9aba_00a_pPosCol m9aba_00a_pNegCol
      8240 8248 21960 21985 16000 5
      48 1
      455 64 (m9aba_00a_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_119 <|
  hr
private theorem m9aba_00a_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_00a_pPos m9aba_00a_pNeg m9aba_00a_pPosCol m9aba_00a_pNegCol
      8240 8248 21960 21985 16000 5
      48 1
      1139 64 m9aba_00a_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_00a_od5_147 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aba_00a_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_00a_pPos m9aba_00a_pNeg m9aba_00a_pPosCol m9aba_00a_pNegCol
      8240 8248 21960 21985 16000 5
      48 1
      6 1 m9aba_00a_od5_boxes = true :=
  m9aba_00a_od5_ok_s0 <|
  m9aba_00a_od5_ok_s1 <|
  m9aba_00a_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
