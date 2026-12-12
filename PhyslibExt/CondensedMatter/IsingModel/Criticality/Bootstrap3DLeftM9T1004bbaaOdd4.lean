/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1004bbaaCore

/-!
# Mixed Odd Chunk 4 for `[0.51675,0.516875]x[1.402,1.40225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t10_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10_04bbaa_od4_0 :
    m9t10_04bbaa_odBoxOk 4
      ⟨40, 41, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_1 :
    m9t10_04bbaa_odBoxOk 4
      ⟨41, 42, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_2 :
    m9t10_04bbaa_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_3 :
    m9t10_04bbaa_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_4 :
    m9t10_04bbaa_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_5 :
    m9t10_04bbaa_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_6 :
    m9t10_04bbaa_odBoxOk 4
      ⟨176, 177, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_7 :
    m9t10_04bbaa_odBoxOk 4
      ⟨177, 178, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_8 :
    m9t10_04bbaa_odBoxOk 4
      ⟨178, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_9 :
    m9t10_04bbaa_odBoxOk 4
      ⟨179, 180, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_10 :
    m9t10_04bbaa_odBoxOk 4
      ⟨180, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_11 :
    m9t10_04bbaa_odBoxOk 4
      ⟨181, 182, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_12 :
    m9t10_04bbaa_odBoxOk 4
      ⟨182, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_13 :
    m9t10_04bbaa_odBoxOk 4
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_14 :
    m9t10_04bbaa_odBoxOk 4
      ⟨184, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_15 :
    m9t10_04bbaa_odBoxOk 4
      ⟨185, 186, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_16 :
    m9t10_04bbaa_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_17 :
    m9t10_04bbaa_odBoxOk 4
      ⟨187, 188, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_18 :
    m9t10_04bbaa_odBoxOk 4
      ⟨188, 189, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_19 :
    m9t10_04bbaa_odBoxOk 4
      ⟨378, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_20 :
    m9t10_04bbaa_odBoxOk 4
      ⟨379, 380, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_21 :
    m9t10_04bbaa_odBoxOk 4
      ⟨380, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_22 :
    m9t10_04bbaa_odBoxOk 4
      ⟨381, 382, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_23 :
    m9t10_04bbaa_odBoxOk 4
      ⟨382, 383, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_24 :
    m9t10_04bbaa_odBoxOk 4
      ⟨383, 384, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_25 :
    m9t10_04bbaa_odBoxOk 4
      ⟨384, 385, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_26 :
    m9t10_04bbaa_odBoxOk 4
      ⟨385, 386, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_27 :
    m9t10_04bbaa_odBoxOk 4
      ⟨772, 773, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_28 :
    m9t10_04bbaa_odBoxOk 4
      ⟨773, 774, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_29 :
    m9t10_04bbaa_odBoxOk 4
      ⟨774, 775, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_30 :
    m9t10_04bbaa_odBoxOk 4
      ⟨775, 776, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_31 :
    m9t10_04bbaa_odBoxOk 4
      ⟨776, 777, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_32 :
    m9t10_04bbaa_odBoxOk 4
      ⟨777, 778, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_33 :
    m9t10_04bbaa_odBoxOk 4
      ⟨778, 779, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_34 :
    m9t10_04bbaa_odBoxOk 4
      ⟨779, 780, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_35 :
    m9t10_04bbaa_odBoxOk 4
      ⟨780, 781, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_36 :
    m9t10_04bbaa_odBoxOk 4
      ⟨781, 782, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_37 :
    m9t10_04bbaa_odBoxOk 4
      ⟨391, 392, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_38 :
    m9t10_04bbaa_odBoxOk 4
      ⟨392, 393, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_39 :
    m9t10_04bbaa_odBoxOk 4
      ⟨393, 394, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_40 :
    m9t10_04bbaa_odBoxOk 4
      ⟨394, 395, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_41 :
    m9t10_04bbaa_odBoxOk 4
      ⟨395, 396, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_42 :
    m9t10_04bbaa_odBoxOk 4
      ⟨396, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_43 :
    m9t10_04bbaa_odBoxOk 4
      ⟨397, 398, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_44 :
    m9t10_04bbaa_odBoxOk 4
      ⟨398, 399, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_45 :
    m9t10_04bbaa_odBoxOk 4
      ⟨399, 400, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_46 :
    m9t10_04bbaa_odBoxOk 4
      ⟨400, 401, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_47 :
    m9t10_04bbaa_odBoxOk 4
      ⟨401, 403, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_48 :
    m9t10_04bbaa_odBoxOk 4
      ⟨403, 405, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_49 :
    m9t10_04bbaa_odBoxOk 4
      ⟨405, 407, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_50 :
    m9t10_04bbaa_odBoxOk 4
      ⟨407, 409, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_51 :
    m9t10_04bbaa_odBoxOk 4
      ⟨409, 411, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_52 :
    m9t10_04bbaa_odBoxOk 4
      ⟨411, 413, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_53 :
    m9t10_04bbaa_odBoxOk 4
      ⟨413, 415, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_54 :
    m9t10_04bbaa_odBoxOk 4
      ⟨415, 417, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_55 :
    m9t10_04bbaa_odBoxOk 4
      ⟨417, 419, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_56 :
    m9t10_04bbaa_odBoxOk 4
      ⟨419, 421, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_57 :
    m9t10_04bbaa_odBoxOk 4
      ⟨421, 423, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_58 :
    m9t10_04bbaa_odBoxOk 4
      ⟨423, 425, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_59 :
    m9t10_04bbaa_odBoxOk 4
      ⟨425, 427, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_60 :
    m9t10_04bbaa_odBoxOk 4
      ⟨427, 429, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_61 :
    m9t10_04bbaa_odBoxOk 4
      ⟨429, 431, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_62 :
    m9t10_04bbaa_odBoxOk 4
      ⟨431, 433, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_63 :
    m9t10_04bbaa_odBoxOk 4
      ⟨433, 435, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_64 :
    m9t10_04bbaa_odBoxOk 4
      ⟨435, 437, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_65 :
    m9t10_04bbaa_odBoxOk 4
      ⟨437, 439, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_66 :
    m9t10_04bbaa_odBoxOk 4
      ⟨439, 441, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_67 :
    m9t10_04bbaa_odBoxOk 4
      ⟨441, 443, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_68 :
    m9t10_04bbaa_odBoxOk 4
      ⟨443, 447, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_69 :
    m9t10_04bbaa_odBoxOk 4
      ⟨447, 451, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_70 :
    m9t10_04bbaa_odBoxOk 4
      ⟨451, 455, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_71 :
    m9t10_04bbaa_odBoxOk 4
      ⟨455, 459, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_72 :
    m9t10_04bbaa_odBoxOk 4
      ⟨459, 463, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_73 :
    m9t10_04bbaa_odBoxOk 4
      ⟨463, 467, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_74 :
    m9t10_04bbaa_odBoxOk 4
      ⟨467, 471, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_75 :
    m9t10_04bbaa_odBoxOk 4
      ⟨471, 475, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_76 :
    m9t10_04bbaa_odBoxOk 4
      ⟨475, 479, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_77 :
    m9t10_04bbaa_odBoxOk 4
      ⟨479, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_78 :
    m9t10_04bbaa_odBoxOk 4
      ⟨483, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_79 :
    m9t10_04bbaa_odBoxOk 4
      ⟨487, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_80 :
    m9t10_04bbaa_odBoxOk 4
      ⟨491, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_81 :
    m9t10_04bbaa_odBoxOk 4
      ⟨495, 499, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_82 :
    m9t10_04bbaa_odBoxOk 4
      ⟨499, 503, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_83 :
    m9t10_04bbaa_odBoxOk 4
      ⟨503, 505, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_84 :
    m9t10_04bbaa_odBoxOk 4
      ⟨505, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_85 :
    m9t10_04bbaa_odBoxOk 4
      ⟨507, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_86 :
    m9t10_04bbaa_odBoxOk 4
      ⟨509, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_87 :
    m9t10_04bbaa_odBoxOk 4
      ⟨511, 513, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_88 :
    m9t10_04bbaa_odBoxOk 4
      ⟨513, 515, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_89 :
    m9t10_04bbaa_odBoxOk 4
      ⟨515, 517, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_90 :
    m9t10_04bbaa_odBoxOk 4
      ⟨517, 519, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_91 :
    m9t10_04bbaa_odBoxOk 4
      ⟨519, 521, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_92 :
    m9t10_04bbaa_odBoxOk 4
      ⟨521, 523, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_93 :
    m9t10_04bbaa_odBoxOk 4
      ⟨523, 525, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_94 :
    m9t10_04bbaa_odBoxOk 4
      ⟨525, 527, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_95 :
    m9t10_04bbaa_odBoxOk 4
      ⟨527, 531, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_96 :
    m9t10_04bbaa_odBoxOk 4
      ⟨531, 535, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_97 :
    m9t10_04bbaa_odBoxOk 4
      ⟨535, 539, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_98 :
    m9t10_04bbaa_odBoxOk 4
      ⟨539, 543, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_99 :
    m9t10_04bbaa_odBoxOk 4
      ⟨543, 547, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_100 :
    m9t10_04bbaa_odBoxOk 4
      ⟨547, 551, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_101 :
    m9t10_04bbaa_odBoxOk 4
      ⟨551, 555, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_102 :
    m9t10_04bbaa_odBoxOk 4
      ⟨555, 559, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_103 :
    m9t10_04bbaa_odBoxOk 4
      ⟨559, 563, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_104 :
    m9t10_04bbaa_odBoxOk 4
      ⟨563, 567, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_105 :
    m9t10_04bbaa_odBoxOk 4
      ⟨567, 571, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_106 :
    m9t10_04bbaa_odBoxOk 4
      ⟨571, 575, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_107 :
    m9t10_04bbaa_odBoxOk 4
      ⟨575, 579, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_108 :
    m9t10_04bbaa_odBoxOk 4
      ⟨579, 583, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_109 :
    m9t10_04bbaa_odBoxOk 4
      ⟨583, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_110 :
    m9t10_04bbaa_odBoxOk 4
      ⟨587, 591, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_111 :
    m9t10_04bbaa_odBoxOk 4
      ⟨591, 595, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_112 :
    m9t10_04bbaa_odBoxOk 4
      ⟨595, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_113 :
    m9t10_04bbaa_odBoxOk 4
      ⟨599, 603, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_114 :
    m9t10_04bbaa_odBoxOk 4
      ⟨603, 611, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_115 :
    m9t10_04bbaa_odBoxOk 4
      ⟨611, 619, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_116 :
    m9t10_04bbaa_odBoxOk 4
      ⟨619, 627, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_117 :
    m9t10_04bbaa_odBoxOk 4
      ⟨627, 635, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_118 :
    m9t10_04bbaa_odBoxOk 4
      ⟨635, 643, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_119 :
    m9t10_04bbaa_odBoxOk 4
      ⟨643, 651, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_120 :
    m9t10_04bbaa_odBoxOk 4
      ⟨651, 659, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_121 :
    m9t10_04bbaa_odBoxOk 4
      ⟨659, 667, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_122 :
    m9t10_04bbaa_odBoxOk 4
      ⟨667, 675, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_123 :
    m9t10_04bbaa_odBoxOk 4
      ⟨675, 683, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_124 :
    m9t10_04bbaa_odBoxOk 4
      ⟨683, 691, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_125 :
    m9t10_04bbaa_odBoxOk 4
      ⟨691, 699, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_126 :
    m9t10_04bbaa_odBoxOk 4
      ⟨699, 707, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_127 :
    m9t10_04bbaa_odBoxOk 4
      ⟨707, 723, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_128 :
    m9t10_04bbaa_odBoxOk 4
      ⟨723, 739, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_129 :
    m9t10_04bbaa_odBoxOk 4
      ⟨739, 755, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_130 :
    m9t10_04bbaa_odBoxOk 4
      ⟨755, 771, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_131 :
    m9t10_04bbaa_odBoxOk 4
      ⟨771, 787, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_132 :
    m9t10_04bbaa_odBoxOk 4
      ⟨787, 803, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_133 :
    m9t10_04bbaa_odBoxOk 4
      ⟨803, 819, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_134 :
    m9t10_04bbaa_odBoxOk 4
      ⟨819, 835, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_135 :
    m9t10_04bbaa_odBoxOk 4
      ⟨835, 851, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_136 :
    m9t10_04bbaa_odBoxOk 4
      ⟨851, 867, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_137 :
    m9t10_04bbaa_odBoxOk 4
      ⟨867, 883, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_138 :
    m9t10_04bbaa_odBoxOk 4
      ⟨883, 899, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_139 :
    m9t10_04bbaa_odBoxOk 4
      ⟨899, 915, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_140 :
    m9t10_04bbaa_odBoxOk 4
      ⟨915, 947, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_141 :
    m9t10_04bbaa_odBoxOk 4
      ⟨947, 979, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_142 :
    m9t10_04bbaa_odBoxOk 4
      ⟨979, 1011, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_143 :
    m9t10_04bbaa_odBoxOk 4
      ⟨1011, 1043, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_144 :
    m9t10_04bbaa_odBoxOk 4
      ⟨1043, 1075, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_145 :
    m9t10_04bbaa_odBoxOk 4
      ⟨1075, 1107, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_146 :
    m9t10_04bbaa_odBoxOk 4
      ⟨1107, 1139, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_147 :
    m9t10_04bbaa_odBoxOk 4
      ⟨1139, 1171, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_148 :
    m9t10_04bbaa_odBoxOk 4
      ⟨1171, 1203, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_149 :
    m9t10_04bbaa_odBoxOk 4
      ⟨1203, 1235, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_150 :
    m9t10_04bbaa_odBoxOk 4
      ⟨1235, 1267, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_151 :
    m9t10_04bbaa_odBoxOk 4
      ⟨1267, 1299, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_152 :
    m9t10_04bbaa_odBoxOk 4
      ⟨1299, 1363, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_153 :
    m9t10_04bbaa_odBoxOk 4
      ⟨1363, 1427, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_154 :
    m9t10_04bbaa_odBoxOk 4
      ⟨1427, 1491, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_155 :
    m9t10_04bbaa_odBoxOk 4
      ⟨1491, 1555, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_156 :
    m9t10_04bbaa_odBoxOk 4
      ⟨1555, 1619, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_157 :
    m9t10_04bbaa_odBoxOk 4
      ⟨1619, 1683, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_158 :
    m9t10_04bbaa_odBoxOk 4
      ⟨1683, 1747, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_159 :
    m9t10_04bbaa_odBoxOk 4
      ⟨1747, 1811, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_160 :
    m9t10_04bbaa_odBoxOk 4
      ⟨1811, 1875, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_161 :
    m9t10_04bbaa_odBoxOk 4
      ⟨1875, 1939, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_162 :
    m9t10_04bbaa_odBoxOk 4
      ⟨1939, 2003, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_163 :
    m9t10_04bbaa_odBoxOk 4
      ⟨2003, 2067, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_164 :
    m9t10_04bbaa_odBoxOk 4
      ⟨2067, 2195, 64, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_165 :
    m9t10_04bbaa_odBoxOk 4
      ⟨2195, 2323, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_166 :
    m9t10_04bbaa_odBoxOk 4
      ⟨2323, 2451, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_167 :
    m9t10_04bbaa_odBoxOk 4
      ⟨2451, 2579, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_168 :
    m9t10_04bbaa_odBoxOk 4
      ⟨2579, 2707, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_169 :
    m9t10_04bbaa_odBoxOk 4
      ⟨2707, 2835, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_170 :
    m9t10_04bbaa_odBoxOk 4
      ⟨5670, 5907, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_171 :
    m9t10_04bbaa_odBoxOk 4
      ⟨5907, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04bbaa_pPos m9t10_04bbaa_pNeg m9t10_04bbaa_pPosCol m9t10_04bbaa_pNegCol
      4134 4135 11216 11218 8000 4
      48 1
      427 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04bbaa_pPos m9t10_04bbaa_pNeg m9t10_04bbaa_pPosCol m9t10_04bbaa_pNegCol
      4134 4135 11216 11218 8000 4
      48 1
      5 1 (m9t10_04bbaa_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_59 <|
  hr
private theorem m9t10_04bbaa_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04bbaa_pPos m9t10_04bbaa_pNeg m9t10_04bbaa_pPosCol m9t10_04bbaa_pNegCol
      4134 4135 11216 11218 8000 4
      48 1
      651 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04bbaa_pPos m9t10_04bbaa_pNeg m9t10_04bbaa_pPosCol m9t10_04bbaa_pNegCol
      4134 4135 11216 11218 8000 4
      48 1
      427 64 (m9t10_04bbaa_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_119 <|
  hr
private theorem m9t10_04bbaa_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04bbaa_pPos m9t10_04bbaa_pNeg m9t10_04bbaa_pPosCol m9t10_04bbaa_pNegCol
      4134 4135 11216 11218 8000 4
      48 1
      651 64 m9t10_04bbaa_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od4_171 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t10_04bbaa_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04bbaa_pPos m9t10_04bbaa_pNeg m9t10_04bbaa_pPosCol m9t10_04bbaa_pNegCol
      4134 4135 11216 11218 8000 4
      48 1
      5 1 m9t10_04bbaa_od4_boxes = true :=
  m9t10_04bbaa_od4_ok_s0 <|
  m9t10_04bbaa_od4_ok_s1 <|
  m9t10_04bbaa_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
