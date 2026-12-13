/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB06aCore

/-!
# Mixed Odd Chunk 5 for `[0.516,0.5165]x[1.381875,1.383438]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9abb_06a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9abb_06a_od5_0 :
    m9abb_06a_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_1 :
    m9abb_06a_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_2 :
    m9abb_06a_odBoxOk 5
      ⟨98, 99, 16, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_3 :
    m9abb_06a_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_4 :
    m9abb_06a_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_5 :
    m9abb_06a_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_6 :
    m9abb_06a_odBoxOk 5
      ⟨201, 202, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_7 :
    m9abb_06a_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_8 :
    m9abb_06a_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_9 :
    m9abb_06a_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_10 :
    m9abb_06a_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_11 :
    m9abb_06a_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_12 :
    m9abb_06a_odBoxOk 5
      ⟨409, 410, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_13 :
    m9abb_06a_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_14 :
    m9abb_06a_odBoxOk 5
      ⟨411, 412, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_15 :
    m9abb_06a_odBoxOk 5
      ⟨412, 413, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_16 :
    m9abb_06a_odBoxOk 5
      ⟨413, 414, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_17 :
    m9abb_06a_odBoxOk 5
      ⟨414, 415, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_18 :
    m9abb_06a_odBoxOk 5
      ⟨415, 416, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_19 :
    m9abb_06a_odBoxOk 5
      ⟨416, 417, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_20 :
    m9abb_06a_odBoxOk 5
      ⟨417, 418, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_21 :
    m9abb_06a_odBoxOk 5
      ⟨418, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_22 :
    m9abb_06a_odBoxOk 5
      ⟨419, 420, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_23 :
    m9abb_06a_odBoxOk 5
      ⟨420, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_24 :
    m9abb_06a_odBoxOk 5
      ⟨421, 422, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_25 :
    m9abb_06a_odBoxOk 5
      ⟨422, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_26 :
    m9abb_06a_odBoxOk 5
      ⟨423, 424, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_27 :
    m9abb_06a_odBoxOk 5
      ⟨424, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_28 :
    m9abb_06a_odBoxOk 5
      ⟨425, 426, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_29 :
    m9abb_06a_odBoxOk 5
      ⟨426, 427, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_30 :
    m9abb_06a_odBoxOk 5
      ⟨427, 428, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_31 :
    m9abb_06a_odBoxOk 5
      ⟨428, 429, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_32 :
    m9abb_06a_odBoxOk 5
      ⟨429, 430, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_33 :
    m9abb_06a_odBoxOk 5
      ⟨430, 431, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_34 :
    m9abb_06a_odBoxOk 5
      ⟨431, 432, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_35 :
    m9abb_06a_odBoxOk 5
      ⟨432, 433, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_36 :
    m9abb_06a_odBoxOk 5
      ⟨433, 434, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_37 :
    m9abb_06a_odBoxOk 5
      ⟨434, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_38 :
    m9abb_06a_odBoxOk 5
      ⟨435, 436, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_39 :
    m9abb_06a_odBoxOk 5
      ⟨436, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_40 :
    m9abb_06a_odBoxOk 5
      ⟨437, 438, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_41 :
    m9abb_06a_odBoxOk 5
      ⟨438, 439, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_42 :
    m9abb_06a_odBoxOk 5
      ⟨439, 440, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_43 :
    m9abb_06a_odBoxOk 5
      ⟨440, 441, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_44 :
    m9abb_06a_odBoxOk 5
      ⟨441, 442, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_45 :
    m9abb_06a_odBoxOk 5
      ⟨442, 443, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_46 :
    m9abb_06a_odBoxOk 5
      ⟨886, 887, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_47 :
    m9abb_06a_odBoxOk 5
      ⟨887, 888, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_48 :
    m9abb_06a_odBoxOk 5
      ⟨888, 889, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_49 :
    m9abb_06a_odBoxOk 5
      ⟨889, 890, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_50 :
    m9abb_06a_odBoxOk 5
      ⟨890, 891, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_51 :
    m9abb_06a_odBoxOk 5
      ⟨891, 892, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_52 :
    m9abb_06a_odBoxOk 5
      ⟨892, 893, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_53 :
    m9abb_06a_odBoxOk 5
      ⟨893, 894, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_54 :
    m9abb_06a_odBoxOk 5
      ⟨447, 448, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_55 :
    m9abb_06a_odBoxOk 5
      ⟨448, 449, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_56 :
    m9abb_06a_odBoxOk 5
      ⟨449, 450, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_57 :
    m9abb_06a_odBoxOk 5
      ⟨450, 451, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_58 :
    m9abb_06a_odBoxOk 5
      ⟨451, 452, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_59 :
    m9abb_06a_odBoxOk 5
      ⟨452, 453, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_60 :
    m9abb_06a_odBoxOk 5
      ⟨453, 454, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_61 :
    m9abb_06a_odBoxOk 5
      ⟨454, 455, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_62 :
    m9abb_06a_odBoxOk 5
      ⟨455, 456, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_63 :
    m9abb_06a_odBoxOk 5
      ⟨456, 457, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_64 :
    m9abb_06a_odBoxOk 5
      ⟨457, 459, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_65 :
    m9abb_06a_odBoxOk 5
      ⟨459, 461, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_66 :
    m9abb_06a_odBoxOk 5
      ⟨461, 463, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_67 :
    m9abb_06a_odBoxOk 5
      ⟨463, 465, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_68 :
    m9abb_06a_odBoxOk 5
      ⟨465, 467, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_69 :
    m9abb_06a_odBoxOk 5
      ⟨467, 469, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_70 :
    m9abb_06a_odBoxOk 5
      ⟨469, 471, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_71 :
    m9abb_06a_odBoxOk 5
      ⟨471, 473, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_72 :
    m9abb_06a_odBoxOk 5
      ⟨473, 477, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_73 :
    m9abb_06a_odBoxOk 5
      ⟨477, 481, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_74 :
    m9abb_06a_odBoxOk 5
      ⟨481, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_75 :
    m9abb_06a_odBoxOk 5
      ⟨485, 489, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_76 :
    m9abb_06a_odBoxOk 5
      ⟨489, 493, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_77 :
    m9abb_06a_odBoxOk 5
      ⟨493, 497, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_78 :
    m9abb_06a_odBoxOk 5
      ⟨497, 501, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_79 :
    m9abb_06a_odBoxOk 5
      ⟨501, 505, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_80 :
    m9abb_06a_odBoxOk 5
      ⟨505, 509, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_81 :
    m9abb_06a_odBoxOk 5
      ⟨509, 517, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_82 :
    m9abb_06a_odBoxOk 5
      ⟨517, 525, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_83 :
    m9abb_06a_odBoxOk 5
      ⟨525, 533, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_84 :
    m9abb_06a_odBoxOk 5
      ⟨533, 541, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_85 :
    m9abb_06a_odBoxOk 5
      ⟨541, 549, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_86 :
    m9abb_06a_odBoxOk 5
      ⟨549, 557, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_87 :
    m9abb_06a_odBoxOk 5
      ⟨557, 565, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_88 :
    m9abb_06a_odBoxOk 5
      ⟨565, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_89 :
    m9abb_06a_odBoxOk 5
      ⟨573, 581, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_90 :
    m9abb_06a_odBoxOk 5
      ⟨581, 589, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_91 :
    m9abb_06a_odBoxOk 5
      ⟨589, 597, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_92 :
    m9abb_06a_odBoxOk 5
      ⟨597, 605, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_93 :
    m9abb_06a_odBoxOk 5
      ⟨605, 621, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_94 :
    m9abb_06a_odBoxOk 5
      ⟨621, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_95 :
    m9abb_06a_odBoxOk 5
      ⟨637, 653, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_96 :
    m9abb_06a_odBoxOk 5
      ⟨653, 669, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_97 :
    m9abb_06a_odBoxOk 5
      ⟨669, 685, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_98 :
    m9abb_06a_odBoxOk 5
      ⟨685, 701, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_99 :
    m9abb_06a_odBoxOk 5
      ⟨701, 717, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_100 :
    m9abb_06a_odBoxOk 5
      ⟨717, 733, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_101 :
    m9abb_06a_odBoxOk 5
      ⟨733, 749, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_102 :
    m9abb_06a_odBoxOk 5
      ⟨749, 765, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_103 :
    m9abb_06a_odBoxOk 5
      ⟨765, 781, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_104 :
    m9abb_06a_odBoxOk 5
      ⟨781, 797, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_105 :
    m9abb_06a_odBoxOk 5
      ⟨797, 813, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_106 :
    m9abb_06a_odBoxOk 5
      ⟨813, 829, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_107 :
    m9abb_06a_odBoxOk 5
      ⟨829, 845, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_108 :
    m9abb_06a_odBoxOk 5
      ⟨845, 861, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_109 :
    m9abb_06a_odBoxOk 5
      ⟨861, 877, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_110 :
    m9abb_06a_odBoxOk 5
      ⟨877, 893, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_111 :
    m9abb_06a_odBoxOk 5
      ⟨893, 909, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_112 :
    m9abb_06a_odBoxOk 5
      ⟨909, 941, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_113 :
    m9abb_06a_odBoxOk 5
      ⟨941, 973, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_114 :
    m9abb_06a_odBoxOk 5
      ⟨973, 1005, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_115 :
    m9abb_06a_odBoxOk 5
      ⟨1005, 1037, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_116 :
    m9abb_06a_odBoxOk 5
      ⟨1037, 1069, 64, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_117 :
    m9abb_06a_odBoxOk 5
      ⟨1069, 1101, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_118 :
    m9abb_06a_odBoxOk 5
      ⟨1101, 1133, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_119 :
    m9abb_06a_odBoxOk 5
      ⟨1133, 1165, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_120 :
    m9abb_06a_odBoxOk 5
      ⟨1165, 1197, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_121 :
    m9abb_06a_odBoxOk 5
      ⟨1197, 1229, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_122 :
    m9abb_06a_odBoxOk 5
      ⟨1229, 1261, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_123 :
    m9abb_06a_odBoxOk 5
      ⟨1261, 1293, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_124 :
    m9abb_06a_odBoxOk 5
      ⟨1293, 1325, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_125 :
    m9abb_06a_odBoxOk 5
      ⟨1325, 1357, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_126 :
    m9abb_06a_odBoxOk 5
      ⟨1357, 1389, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_127 :
    m9abb_06a_odBoxOk 5
      ⟨1389, 1421, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_128 :
    m9abb_06a_odBoxOk 5
      ⟨1421, 1453, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_129 :
    m9abb_06a_odBoxOk 5
      ⟨1453, 1517, 64, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_130 :
    m9abb_06a_odBoxOk 5
      ⟨1517, 1581, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_131 :
    m9abb_06a_odBoxOk 5
      ⟨1581, 1645, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_132 :
    m9abb_06a_odBoxOk 5
      ⟨1645, 1709, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_133 :
    m9abb_06a_odBoxOk 5
      ⟨1709, 1773, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_134 :
    m9abb_06a_odBoxOk 5
      ⟨1773, 1837, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_135 :
    m9abb_06a_odBoxOk 5
      ⟨1837, 1901, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_136 :
    m9abb_06a_odBoxOk 5
      ⟨1901, 1965, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_137 :
    m9abb_06a_odBoxOk 5
      ⟨1965, 2029, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_138 :
    m9abb_06a_odBoxOk 5
      ⟨2029, 2093, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_139 :
    m9abb_06a_odBoxOk 5
      ⟨2093, 2157, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_140 :
    m9abb_06a_odBoxOk 5
      ⟨2157, 2221, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_141 :
    m9abb_06a_odBoxOk 5
      ⟨2221, 2285, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_142 :
    m9abb_06a_odBoxOk 5
      ⟨2285, 2413, 64, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_143 :
    m9abb_06a_odBoxOk 5
      ⟨2413, 2541, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_144 :
    m9abb_06a_odBoxOk 5
      ⟨2541, 2669, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_145 :
    m9abb_06a_odBoxOk 5
      ⟨2669, 2797, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_146 :
    m9abb_06a_odBoxOk 5
      ⟨2797, 2925, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_147 :
    m9abb_06a_odBoxOk 5
      ⟨2925, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06a_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06a_pPos m9abb_06a_pNeg m9abb_06a_pPosCol m9abb_06a_pNegCol
      8256 8264 22110 22135 16000 5
      48 1
      453 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06a_pPos m9abb_06a_pNeg m9abb_06a_pPosCol m9abb_06a_pNegCol
      8256 8264 22110 22135 16000 5
      48 1
      6 1 (m9abb_06a_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_59 <|
  hr
private theorem m9abb_06a_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06a_pPos m9abb_06a_pNeg m9abb_06a_pPosCol m9abb_06a_pNegCol
      8256 8264 22110 22135 16000 5
      48 1
      1165 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06a_pPos m9abb_06a_pNeg m9abb_06a_pPosCol m9abb_06a_pNegCol
      8256 8264 22110 22135 16000 5
      48 1
      453 64 (m9abb_06a_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_119 <|
  hr
private theorem m9abb_06a_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06a_pPos m9abb_06a_pNeg m9abb_06a_pPosCol m9abb_06a_pNegCol
      8256 8264 22110 22135 16000 5
      48 1
      1165 64 m9abb_06a_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06a_od5_147 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9abb_06a_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06a_pPos m9abb_06a_pNeg m9abb_06a_pPosCol m9abb_06a_pNegCol
      8256 8264 22110 22135 16000 5
      48 1
      6 1 m9abb_06a_od5_boxes = true :=
  m9abb_06a_od5_ok_s0 <|
  m9abb_06a_od5_ok_s1 <|
  m9abb_06a_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
