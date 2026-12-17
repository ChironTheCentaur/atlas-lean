/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400abaaCore

/-!
# Mixed Odd Chunk 5 for `[0.5177,0.51805]x[1.32,1.32125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b4_00abaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_00abaa_od5_0 :
    b4_00abaa_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_1 :
    b4_00abaa_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_2 :
    b4_00abaa_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_3 :
    b4_00abaa_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_4 :
    b4_00abaa_odBoxOk 5
      ⟨199, 200, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_5 :
    b4_00abaa_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_6 :
    b4_00abaa_odBoxOk 5
      ⟨201, 202, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_7 :
    b4_00abaa_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_8 :
    b4_00abaa_odBoxOk 5
      ⟨203, 204, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_9 :
    b4_00abaa_odBoxOk 5
      ⟨408, 409, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_10 :
    b4_00abaa_odBoxOk 5
      ⟨409, 410, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_11 :
    b4_00abaa_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_12 :
    b4_00abaa_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_13 :
    b4_00abaa_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_14 :
    b4_00abaa_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_15 :
    b4_00abaa_odBoxOk 5
      ⟨414, 415, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_16 :
    b4_00abaa_odBoxOk 5
      ⟨415, 416, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_17 :
    b4_00abaa_odBoxOk 5
      ⟨416, 417, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_18 :
    b4_00abaa_odBoxOk 5
      ⟨417, 418, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_19 :
    b4_00abaa_odBoxOk 5
      ⟨418, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_20 :
    b4_00abaa_odBoxOk 5
      ⟨419, 420, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_21 :
    b4_00abaa_odBoxOk 5
      ⟨420, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_22 :
    b4_00abaa_odBoxOk 5
      ⟨421, 422, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_23 :
    b4_00abaa_odBoxOk 5
      ⟨422, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_24 :
    b4_00abaa_odBoxOk 5
      ⟨423, 424, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_25 :
    b4_00abaa_odBoxOk 5
      ⟨424, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_26 :
    b4_00abaa_odBoxOk 5
      ⟨425, 426, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_27 :
    b4_00abaa_odBoxOk 5
      ⟨426, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_28 :
    b4_00abaa_odBoxOk 5
      ⟨427, 428, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_29 :
    b4_00abaa_odBoxOk 5
      ⟨428, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_30 :
    b4_00abaa_odBoxOk 5
      ⟨429, 430, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_31 :
    b4_00abaa_odBoxOk 5
      ⟨430, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_32 :
    b4_00abaa_odBoxOk 5
      ⟨431, 432, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_33 :
    b4_00abaa_odBoxOk 5
      ⟨432, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_34 :
    b4_00abaa_odBoxOk 5
      ⟨433, 434, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_35 :
    b4_00abaa_odBoxOk 5
      ⟨434, 435, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_36 :
    b4_00abaa_odBoxOk 5
      ⟨435, 436, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_37 :
    b4_00abaa_odBoxOk 5
      ⟨436, 437, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_38 :
    b4_00abaa_odBoxOk 5
      ⟨437, 438, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_39 :
    b4_00abaa_odBoxOk 5
      ⟨438, 439, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_40 :
    b4_00abaa_odBoxOk 5
      ⟨439, 440, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_41 :
    b4_00abaa_odBoxOk 5
      ⟨440, 441, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_42 :
    b4_00abaa_odBoxOk 5
      ⟨441, 443, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_43 :
    b4_00abaa_odBoxOk 5
      ⟨443, 445, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_44 :
    b4_00abaa_odBoxOk 5
      ⟨445, 447, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_45 :
    b4_00abaa_odBoxOk 5
      ⟨447, 449, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_46 :
    b4_00abaa_odBoxOk 5
      ⟨449, 451, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_47 :
    b4_00abaa_odBoxOk 5
      ⟨451, 453, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_48 :
    b4_00abaa_odBoxOk 5
      ⟨453, 455, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_49 :
    b4_00abaa_odBoxOk 5
      ⟨455, 457, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_50 :
    b4_00abaa_odBoxOk 5
      ⟨457, 459, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_51 :
    b4_00abaa_odBoxOk 5
      ⟨459, 461, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_52 :
    b4_00abaa_odBoxOk 5
      ⟨461, 463, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_53 :
    b4_00abaa_odBoxOk 5
      ⟨463, 465, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_54 :
    b4_00abaa_odBoxOk 5
      ⟨465, 467, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_55 :
    b4_00abaa_odBoxOk 5
      ⟨467, 469, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_56 :
    b4_00abaa_odBoxOk 5
      ⟨469, 471, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_57 :
    b4_00abaa_odBoxOk 5
      ⟨471, 473, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_58 :
    b4_00abaa_odBoxOk 5
      ⟨473, 475, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_59 :
    b4_00abaa_odBoxOk 5
      ⟨475, 477, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_60 :
    b4_00abaa_odBoxOk 5
      ⟨477, 479, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_61 :
    b4_00abaa_odBoxOk 5
      ⟨479, 481, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_62 :
    b4_00abaa_odBoxOk 5
      ⟨481, 483, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_63 :
    b4_00abaa_odBoxOk 5
      ⟨483, 485, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_64 :
    b4_00abaa_odBoxOk 5
      ⟨485, 487, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_65 :
    b4_00abaa_odBoxOk 5
      ⟨487, 489, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_66 :
    b4_00abaa_odBoxOk 5
      ⟨489, 493, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_67 :
    b4_00abaa_odBoxOk 5
      ⟨493, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_68 :
    b4_00abaa_odBoxOk 5
      ⟨497, 501, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_69 :
    b4_00abaa_odBoxOk 5
      ⟨501, 505, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_70 :
    b4_00abaa_odBoxOk 5
      ⟨505, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_71 :
    b4_00abaa_odBoxOk 5
      ⟨509, 513, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_72 :
    b4_00abaa_odBoxOk 5
      ⟨513, 517, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_73 :
    b4_00abaa_odBoxOk 5
      ⟨517, 521, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_74 :
    b4_00abaa_odBoxOk 5
      ⟨521, 525, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_75 :
    b4_00abaa_odBoxOk 5
      ⟨525, 529, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_76 :
    b4_00abaa_odBoxOk 5
      ⟨529, 533, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_77 :
    b4_00abaa_odBoxOk 5
      ⟨533, 537, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_78 :
    b4_00abaa_odBoxOk 5
      ⟨537, 541, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_79 :
    b4_00abaa_odBoxOk 5
      ⟨541, 545, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_80 :
    b4_00abaa_odBoxOk 5
      ⟨545, 553, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_81 :
    b4_00abaa_odBoxOk 5
      ⟨553, 561, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_82 :
    b4_00abaa_odBoxOk 5
      ⟨561, 569, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_83 :
    b4_00abaa_odBoxOk 5
      ⟨569, 577, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_84 :
    b4_00abaa_odBoxOk 5
      ⟨577, 585, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_85 :
    b4_00abaa_odBoxOk 5
      ⟨585, 593, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_86 :
    b4_00abaa_odBoxOk 5
      ⟨593, 601, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_87 :
    b4_00abaa_odBoxOk 5
      ⟨601, 609, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_88 :
    b4_00abaa_odBoxOk 5
      ⟨609, 617, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_89 :
    b4_00abaa_odBoxOk 5
      ⟨617, 625, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_90 :
    b4_00abaa_odBoxOk 5
      ⟨625, 633, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_91 :
    b4_00abaa_odBoxOk 5
      ⟨633, 641, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_92 :
    b4_00abaa_odBoxOk 5
      ⟨641, 649, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_93 :
    b4_00abaa_odBoxOk 5
      ⟨649, 657, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_94 :
    b4_00abaa_odBoxOk 5
      ⟨657, 665, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_95 :
    b4_00abaa_odBoxOk 5
      ⟨665, 681, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_96 :
    b4_00abaa_odBoxOk 5
      ⟨681, 697, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_97 :
    b4_00abaa_odBoxOk 5
      ⟨697, 713, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_98 :
    b4_00abaa_odBoxOk 5
      ⟨713, 729, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_99 :
    b4_00abaa_odBoxOk 5
      ⟨729, 745, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_100 :
    b4_00abaa_odBoxOk 5
      ⟨745, 761, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_101 :
    b4_00abaa_odBoxOk 5
      ⟨761, 777, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_102 :
    b4_00abaa_odBoxOk 5
      ⟨777, 793, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_103 :
    b4_00abaa_odBoxOk 5
      ⟨793, 809, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_104 :
    b4_00abaa_odBoxOk 5
      ⟨809, 825, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_105 :
    b4_00abaa_odBoxOk 5
      ⟨825, 841, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_106 :
    b4_00abaa_odBoxOk 5
      ⟨841, 857, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_107 :
    b4_00abaa_odBoxOk 5
      ⟨857, 873, 64, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_108 :
    b4_00abaa_odBoxOk 5
      ⟨873, 905, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_109 :
    b4_00abaa_odBoxOk 5
      ⟨905, 937, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_110 :
    b4_00abaa_odBoxOk 5
      ⟨937, 969, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_111 :
    b4_00abaa_odBoxOk 5
      ⟨969, 1001, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_112 :
    b4_00abaa_odBoxOk 5
      ⟨1001, 1033, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_113 :
    b4_00abaa_odBoxOk 5
      ⟨1033, 1065, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_114 :
    b4_00abaa_odBoxOk 5
      ⟨1065, 1097, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_115 :
    b4_00abaa_odBoxOk 5
      ⟨1097, 1129, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_116 :
    b4_00abaa_odBoxOk 5
      ⟨1129, 1161, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_117 :
    b4_00abaa_odBoxOk 5
      ⟨1161, 1193, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_118 :
    b4_00abaa_odBoxOk 5
      ⟨1193, 1257, 64, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_119 :
    b4_00abaa_odBoxOk 5
      ⟨1257, 1321, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_120 :
    b4_00abaa_odBoxOk 5
      ⟨1321, 1385, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_121 :
    b4_00abaa_odBoxOk 5
      ⟨1385, 1449, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_122 :
    b4_00abaa_odBoxOk 5
      ⟨1449, 1513, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_123 :
    b4_00abaa_odBoxOk 5
      ⟨1513, 1577, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_124 :
    b4_00abaa_odBoxOk 5
      ⟨1577, 1641, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_125 :
    b4_00abaa_odBoxOk 5
      ⟨1641, 1705, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_126 :
    b4_00abaa_odBoxOk 5
      ⟨1705, 1769, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_127 :
    b4_00abaa_odBoxOk 5
      ⟨1769, 1897, 64, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_128 :
    b4_00abaa_odBoxOk 5
      ⟨1897, 2025, 64, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_129 :
    b4_00abaa_odBoxOk 5
      ⟨2025, 2153, 64, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_130 :
    b4_00abaa_odBoxOk 5
      ⟨2153, 2281, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_131 :
    b4_00abaa_odBoxOk 5
      ⟨2281, 2409, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_132 :
    b4_00abaa_odBoxOk 5
      ⟨2409, 2537, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_133 :
    b4_00abaa_odBoxOk 5
      ⟨2537, 2665, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_134 :
    b4_00abaa_odBoxOk 5
      ⟨2665, 2793, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_135 :
    b4_00abaa_odBoxOk 5
      ⟨2793, 2921, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_136 :
    b4_00abaa_odBoxOk 5
      ⟨2921, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abaa_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00abaa_pPos b4_00abaa_pNeg b4_00abaa_pPosCol b4_00abaa_pNegCol
      10354 10361 26400 26425 20000 5
      48 1
      477 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00abaa_pPos b4_00abaa_pNeg b4_00abaa_pPosCol b4_00abaa_pNegCol
      10354 10361 26400 26425 20000 5
      48 1
      6 1 (b4_00abaa_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_59 <|
  hr
private theorem b4_00abaa_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00abaa_pPos b4_00abaa_pNeg b4_00abaa_pPosCol b4_00abaa_pNegCol
      10354 10361 26400 26425 20000 5
      48 1
      1321 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00abaa_pPos b4_00abaa_pNeg b4_00abaa_pPosCol b4_00abaa_pNegCol
      10354 10361 26400 26425 20000 5
      48 1
      477 64 (b4_00abaa_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_119 <|
  hr
private theorem b4_00abaa_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00abaa_pPos b4_00abaa_pNeg b4_00abaa_pPosCol b4_00abaa_pNegCol
      10354 10361 26400 26425 20000 5
      48 1
      1321 64 b4_00abaa_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abaa_od5_136 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_00abaa_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00abaa_pPos b4_00abaa_pNeg b4_00abaa_pPosCol b4_00abaa_pNegCol
      10354 10361 26400 26425 20000 5
      48 1
      6 1 b4_00abaa_od5_boxes = true :=
  b4_00abaa_od5_ok_s0 <|
  b4_00abaa_od5_ok_s1 <|
  b4_00abaa_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
