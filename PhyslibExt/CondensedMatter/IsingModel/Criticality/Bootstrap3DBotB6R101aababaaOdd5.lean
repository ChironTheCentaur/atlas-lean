/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R101aababaaCore

/-!
# Mixed Odd Chunk 5 for `[0.517,0.517044]x[1.397375,1.397438]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6r1_01aababaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_01aababaa_od5_0 :
    b6r1_01aababaa_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_1 :
    b6r1_01aababaa_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_2 :
    b6r1_01aababaa_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_3 :
    b6r1_01aababaa_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_4 :
    b6r1_01aababaa_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_5 :
    b6r1_01aababaa_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_6 :
    b6r1_01aababaa_odBoxOk 5
      ⟨201, 202, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_7 :
    b6r1_01aababaa_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_8 :
    b6r1_01aababaa_odBoxOk 5
      ⟨203, 204, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_9 :
    b6r1_01aababaa_odBoxOk 5
      ⟨204, 205, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_10 :
    b6r1_01aababaa_odBoxOk 5
      ⟨205, 206, 32, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_11 :
    b6r1_01aababaa_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_12 :
    b6r1_01aababaa_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_13 :
    b6r1_01aababaa_odBoxOk 5
      ⟨414, 415, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_14 :
    b6r1_01aababaa_odBoxOk 5
      ⟨415, 416, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_15 :
    b6r1_01aababaa_odBoxOk 5
      ⟨416, 417, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_16 :
    b6r1_01aababaa_odBoxOk 5
      ⟨417, 418, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_17 :
    b6r1_01aababaa_odBoxOk 5
      ⟨418, 419, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_18 :
    b6r1_01aababaa_odBoxOk 5
      ⟨419, 420, 64, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_19 :
    b6r1_01aababaa_odBoxOk 5
      ⟨840, 841, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_20 :
    b6r1_01aababaa_odBoxOk 5
      ⟨841, 842, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_21 :
    b6r1_01aababaa_odBoxOk 5
      ⟨842, 843, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_22 :
    b6r1_01aababaa_odBoxOk 5
      ⟨843, 844, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_23 :
    b6r1_01aababaa_odBoxOk 5
      ⟨844, 845, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_24 :
    b6r1_01aababaa_odBoxOk 5
      ⟨845, 846, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_25 :
    b6r1_01aababaa_odBoxOk 5
      ⟨423, 424, 64, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_26 :
    b6r1_01aababaa_odBoxOk 5
      ⟨424, 425, 64, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_27 :
    b6r1_01aababaa_odBoxOk 5
      ⟨425, 426, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_28 :
    b6r1_01aababaa_odBoxOk 5
      ⟨426, 427, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_29 :
    b6r1_01aababaa_odBoxOk 5
      ⟨427, 428, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_30 :
    b6r1_01aababaa_odBoxOk 5
      ⟨428, 429, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_31 :
    b6r1_01aababaa_odBoxOk 5
      ⟨429, 430, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_32 :
    b6r1_01aababaa_odBoxOk 5
      ⟨430, 431, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_33 :
    b6r1_01aababaa_odBoxOk 5
      ⟨431, 432, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_34 :
    b6r1_01aababaa_odBoxOk 5
      ⟨432, 433, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_35 :
    b6r1_01aababaa_odBoxOk 5
      ⟨433, 434, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_36 :
    b6r1_01aababaa_odBoxOk 5
      ⟨434, 435, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_37 :
    b6r1_01aababaa_odBoxOk 5
      ⟨435, 436, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_38 :
    b6r1_01aababaa_odBoxOk 5
      ⟨436, 437, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_39 :
    b6r1_01aababaa_odBoxOk 5
      ⟨437, 438, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_40 :
    b6r1_01aababaa_odBoxOk 5
      ⟨438, 439, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_41 :
    b6r1_01aababaa_odBoxOk 5
      ⟨439, 440, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_42 :
    b6r1_01aababaa_odBoxOk 5
      ⟨440, 441, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_43 :
    b6r1_01aababaa_odBoxOk 5
      ⟨441, 442, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_44 :
    b6r1_01aababaa_odBoxOk 5
      ⟨442, 443, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_45 :
    b6r1_01aababaa_odBoxOk 5
      ⟨443, 444, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_46 :
    b6r1_01aababaa_odBoxOk 5
      ⟨444, 445, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_47 :
    b6r1_01aababaa_odBoxOk 5
      ⟨445, 446, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_48 :
    b6r1_01aababaa_odBoxOk 5
      ⟨446, 447, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_49 :
    b6r1_01aababaa_odBoxOk 5
      ⟨447, 448, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_50 :
    b6r1_01aababaa_odBoxOk 5
      ⟨448, 449, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_51 :
    b6r1_01aababaa_odBoxOk 5
      ⟨449, 450, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_52 :
    b6r1_01aababaa_odBoxOk 5
      ⟨450, 451, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_53 :
    b6r1_01aababaa_odBoxOk 5
      ⟨451, 452, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_54 :
    b6r1_01aababaa_odBoxOk 5
      ⟨452, 453, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_55 :
    b6r1_01aababaa_odBoxOk 5
      ⟨453, 454, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_56 :
    b6r1_01aababaa_odBoxOk 5
      ⟨454, 455, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_57 :
    b6r1_01aababaa_odBoxOk 5
      ⟨455, 456, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_58 :
    b6r1_01aababaa_odBoxOk 5
      ⟨456, 457, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_59 :
    b6r1_01aababaa_odBoxOk 5
      ⟨457, 458, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_60 :
    b6r1_01aababaa_odBoxOk 5
      ⟨458, 459, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_61 :
    b6r1_01aababaa_odBoxOk 5
      ⟨459, 460, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_62 :
    b6r1_01aababaa_odBoxOk 5
      ⟨460, 461, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_63 :
    b6r1_01aababaa_odBoxOk 5
      ⟨461, 462, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_64 :
    b6r1_01aababaa_odBoxOk 5
      ⟨462, 463, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_65 :
    b6r1_01aababaa_odBoxOk 5
      ⟨463, 464, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_66 :
    b6r1_01aababaa_odBoxOk 5
      ⟨464, 465, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_67 :
    b6r1_01aababaa_odBoxOk 5
      ⟨465, 466, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_68 :
    b6r1_01aababaa_odBoxOk 5
      ⟨466, 467, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_69 :
    b6r1_01aababaa_odBoxOk 5
      ⟨467, 468, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_70 :
    b6r1_01aababaa_odBoxOk 5
      ⟨468, 469, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_71 :
    b6r1_01aababaa_odBoxOk 5
      ⟨469, 470, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_72 :
    b6r1_01aababaa_odBoxOk 5
      ⟨470, 471, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_73 :
    b6r1_01aababaa_odBoxOk 5
      ⟨471, 472, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_74 :
    b6r1_01aababaa_odBoxOk 5
      ⟨472, 473, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_75 :
    b6r1_01aababaa_odBoxOk 5
      ⟨473, 474, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_76 :
    b6r1_01aababaa_odBoxOk 5
      ⟨474, 475, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_77 :
    b6r1_01aababaa_odBoxOk 5
      ⟨475, 476, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_78 :
    b6r1_01aababaa_odBoxOk 5
      ⟨476, 477, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_79 :
    b6r1_01aababaa_odBoxOk 5
      ⟨477, 479, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_80 :
    b6r1_01aababaa_odBoxOk 5
      ⟨479, 481, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_81 :
    b6r1_01aababaa_odBoxOk 5
      ⟨481, 483, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_82 :
    b6r1_01aababaa_odBoxOk 5
      ⟨483, 485, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_83 :
    b6r1_01aababaa_odBoxOk 5
      ⟨485, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_84 :
    b6r1_01aababaa_odBoxOk 5
      ⟨487, 489, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_85 :
    b6r1_01aababaa_odBoxOk 5
      ⟨489, 491, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_86 :
    b6r1_01aababaa_odBoxOk 5
      ⟨491, 493, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_87 :
    b6r1_01aababaa_odBoxOk 5
      ⟨493, 495, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_88 :
    b6r1_01aababaa_odBoxOk 5
      ⟨495, 497, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_89 :
    b6r1_01aababaa_odBoxOk 5
      ⟨497, 499, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_90 :
    b6r1_01aababaa_odBoxOk 5
      ⟨499, 501, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_91 :
    b6r1_01aababaa_odBoxOk 5
      ⟨501, 503, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_92 :
    b6r1_01aababaa_odBoxOk 5
      ⟨503, 505, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_93 :
    b6r1_01aababaa_odBoxOk 5
      ⟨505, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_94 :
    b6r1_01aababaa_odBoxOk 5
      ⟨507, 511, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_95 :
    b6r1_01aababaa_odBoxOk 5
      ⟨511, 515, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_96 :
    b6r1_01aababaa_odBoxOk 5
      ⟨515, 519, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_97 :
    b6r1_01aababaa_odBoxOk 5
      ⟨519, 523, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_98 :
    b6r1_01aababaa_odBoxOk 5
      ⟨523, 527, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_99 :
    b6r1_01aababaa_odBoxOk 5
      ⟨527, 531, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_100 :
    b6r1_01aababaa_odBoxOk 5
      ⟨531, 535, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_101 :
    b6r1_01aababaa_odBoxOk 5
      ⟨535, 539, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_102 :
    b6r1_01aababaa_odBoxOk 5
      ⟨539, 543, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_103 :
    b6r1_01aababaa_odBoxOk 5
      ⟨543, 547, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_104 :
    b6r1_01aababaa_odBoxOk 5
      ⟨547, 551, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_105 :
    b6r1_01aababaa_odBoxOk 5
      ⟨551, 555, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_106 :
    b6r1_01aababaa_odBoxOk 5
      ⟨555, 559, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_107 :
    b6r1_01aababaa_odBoxOk 5
      ⟨559, 563, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_108 :
    b6r1_01aababaa_odBoxOk 5
      ⟨563, 567, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_109 :
    b6r1_01aababaa_odBoxOk 5
      ⟨567, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_110 :
    b6r1_01aababaa_odBoxOk 5
      ⟨571, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_111 :
    b6r1_01aababaa_odBoxOk 5
      ⟨575, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_112 :
    b6r1_01aababaa_odBoxOk 5
      ⟨579, 587, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_113 :
    b6r1_01aababaa_odBoxOk 5
      ⟨587, 595, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_114 :
    b6r1_01aababaa_odBoxOk 5
      ⟨595, 603, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_115 :
    b6r1_01aababaa_odBoxOk 5
      ⟨603, 611, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_116 :
    b6r1_01aababaa_odBoxOk 5
      ⟨611, 619, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_117 :
    b6r1_01aababaa_odBoxOk 5
      ⟨619, 627, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_118 :
    b6r1_01aababaa_odBoxOk 5
      ⟨627, 635, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_119 :
    b6r1_01aababaa_odBoxOk 5
      ⟨635, 643, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_120 :
    b6r1_01aababaa_odBoxOk 5
      ⟨643, 651, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_121 :
    b6r1_01aababaa_odBoxOk 5
      ⟨651, 659, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_122 :
    b6r1_01aababaa_odBoxOk 5
      ⟨659, 667, 64, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_123 :
    b6r1_01aababaa_odBoxOk 5
      ⟨667, 675, 64, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_124 :
    b6r1_01aababaa_odBoxOk 5
      ⟨675, 683, 64, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_125 :
    b6r1_01aababaa_odBoxOk 5
      ⟨683, 691, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_126 :
    b6r1_01aababaa_odBoxOk 5
      ⟨691, 699, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_127 :
    b6r1_01aababaa_odBoxOk 5
      ⟨699, 707, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_128 :
    b6r1_01aababaa_odBoxOk 5
      ⟨707, 715, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_129 :
    b6r1_01aababaa_odBoxOk 5
      ⟨715, 723, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_130 :
    b6r1_01aababaa_odBoxOk 5
      ⟨723, 731, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_131 :
    b6r1_01aababaa_odBoxOk 5
      ⟨731, 739, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_132 :
    b6r1_01aababaa_odBoxOk 5
      ⟨739, 747, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_133 :
    b6r1_01aababaa_odBoxOk 5
      ⟨747, 755, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_134 :
    b6r1_01aababaa_odBoxOk 5
      ⟨755, 763, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_135 :
    b6r1_01aababaa_odBoxOk 5
      ⟨763, 771, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_136 :
    b6r1_01aababaa_odBoxOk 5
      ⟨771, 779, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_137 :
    b6r1_01aababaa_odBoxOk 5
      ⟨779, 795, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_138 :
    b6r1_01aababaa_odBoxOk 5
      ⟨795, 811, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_139 :
    b6r1_01aababaa_odBoxOk 5
      ⟨811, 827, 64, 36, 12, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_140 :
    b6r1_01aababaa_odBoxOk 5
      ⟨827, 843, 64, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_141 :
    b6r1_01aababaa_odBoxOk 5
      ⟨843, 859, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_142 :
    b6r1_01aababaa_odBoxOk 5
      ⟨859, 875, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_143 :
    b6r1_01aababaa_odBoxOk 5
      ⟨875, 891, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_144 :
    b6r1_01aababaa_odBoxOk 5
      ⟨891, 907, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_145 :
    b6r1_01aababaa_odBoxOk 5
      ⟨907, 923, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_146 :
    b6r1_01aababaa_odBoxOk 5
      ⟨923, 939, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_147 :
    b6r1_01aababaa_odBoxOk 5
      ⟨939, 955, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_148 :
    b6r1_01aababaa_odBoxOk 5
      ⟨955, 971, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_149 :
    b6r1_01aababaa_odBoxOk 5
      ⟨971, 987, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_150 :
    b6r1_01aababaa_odBoxOk 5
      ⟨987, 1003, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_151 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1003, 1019, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_152 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1019, 1035, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_153 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1035, 1051, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_154 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1051, 1067, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_155 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1067, 1083, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_156 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1083, 1099, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_157 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1099, 1115, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_158 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1115, 1131, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_159 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1131, 1163, 64, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_160 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1163, 1195, 64, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_161 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1195, 1227, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_162 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1227, 1259, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_163 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1259, 1291, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_164 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1291, 1323, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_165 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1323, 1355, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_166 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1355, 1387, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_167 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1387, 1419, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_168 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1419, 1451, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_169 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1451, 1483, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_170 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1483, 1515, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_171 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1515, 1547, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_172 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1547, 1579, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_173 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1579, 1611, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_174 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1611, 1643, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_175 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1643, 1675, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_176 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1675, 1707, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_177 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1707, 1771, 64, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_178 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1771, 1835, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_179 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1835, 1899, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_180 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1899, 1963, 64, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_181 :
    b6r1_01aababaa_odBoxOk 5
      ⟨1963, 2027, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_182 :
    b6r1_01aababaa_odBoxOk 5
      ⟨2027, 2091, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_183 :
    b6r1_01aababaa_odBoxOk 5
      ⟨2091, 2155, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_184 :
    b6r1_01aababaa_odBoxOk 5
      ⟨2155, 2219, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_185 :
    b6r1_01aababaa_odBoxOk 5
      ⟨2219, 2283, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_186 :
    b6r1_01aababaa_odBoxOk 5
      ⟨2283, 2347, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_187 :
    b6r1_01aababaa_odBoxOk 5
      ⟨2347, 2411, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_188 :
    b6r1_01aababaa_odBoxOk 5
      ⟨2411, 2475, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_189 :
    b6r1_01aababaa_odBoxOk 5
      ⟨2475, 2539, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_190 :
    b6r1_01aababaa_odBoxOk 5
      ⟨2539, 2603, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_191 :
    b6r1_01aababaa_odBoxOk 5
      ⟨2603, 2667, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_192 :
    b6r1_01aababaa_odBoxOk 5
      ⟨2667, 2731, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_193 :
    b6r1_01aababaa_odBoxOk 5
      ⟨2731, 2795, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_194 :
    b6r1_01aababaa_odBoxOk 5
      ⟨2795, 2859, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_195 :
    b6r1_01aababaa_odBoxOk 5
      ⟨2859, 2923, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_196 :
    b6r1_01aababaa_odBoxOk 5
      ⟨2923, 3051, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_197 :
    b6r1_01aababaa_odBoxOk 5
      ⟨3051, 3072, 64, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 5
      48 1
      458 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 5
      48 1
      6 1 (b6r1_01aababaa_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_59 <|
  hr
private theorem b6r1_01aababaa_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 5
      48 1
      643 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 5
      48 1
      458 64 (b6r1_01aababaa_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_119 <|
  hr
private theorem b6r1_01aababaa_od5_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 5
      48 1
      1899 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 5
      48 1
      643 64 (b6r1_01aababaa_od5_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_179 <|
  hr
private theorem b6r1_01aababaa_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 5
      48 1
      1899 64 b6r1_01aababaa_od5_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od5_197 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r1_01aababaa_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 5
      48 1
      6 1 b6r1_01aababaa_od5_boxes = true :=
  b6r1_01aababaa_od5_ok_s0 <|
  b6r1_01aababaa_od5_ok_s1 <|
  b6r1_01aababaa_od5_ok_s2 <|
  b6r1_01aababaa_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
