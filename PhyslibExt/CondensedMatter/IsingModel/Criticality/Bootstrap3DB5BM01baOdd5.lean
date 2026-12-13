/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BM01baCore

/-!
# Mixed Odd Chunk 5 for `[0.51805,0.5184]x[1.38725,1.38775]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b5bm_01ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bm_01ba_od5_0 :
    b5bm_01ba_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_1 :
    b5bm_01ba_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_2 :
    b5bm_01ba_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_3 :
    b5bm_01ba_odBoxOk 5
      ⟨197, 198, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_4 :
    b5bm_01ba_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_5 :
    b5bm_01ba_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_6 :
    b5bm_01ba_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_7 :
    b5bm_01ba_odBoxOk 5
      ⟨201, 202, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_8 :
    b5bm_01ba_odBoxOk 5
      ⟨404, 405, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_9 :
    b5bm_01ba_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_10 :
    b5bm_01ba_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_11 :
    b5bm_01ba_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_12 :
    b5bm_01ba_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_13 :
    b5bm_01ba_odBoxOk 5
      ⟨409, 410, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_14 :
    b5bm_01ba_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_15 :
    b5bm_01ba_odBoxOk 5
      ⟨411, 412, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_16 :
    b5bm_01ba_odBoxOk 5
      ⟨412, 413, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_17 :
    b5bm_01ba_odBoxOk 5
      ⟨413, 414, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_18 :
    b5bm_01ba_odBoxOk 5
      ⟨414, 415, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_19 :
    b5bm_01ba_odBoxOk 5
      ⟨415, 416, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_20 :
    b5bm_01ba_odBoxOk 5
      ⟨416, 417, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_21 :
    b5bm_01ba_odBoxOk 5
      ⟨417, 418, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_22 :
    b5bm_01ba_odBoxOk 5
      ⟨418, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_23 :
    b5bm_01ba_odBoxOk 5
      ⟨419, 420, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_24 :
    b5bm_01ba_odBoxOk 5
      ⟨420, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_25 :
    b5bm_01ba_odBoxOk 5
      ⟨421, 422, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_26 :
    b5bm_01ba_odBoxOk 5
      ⟨422, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_27 :
    b5bm_01ba_odBoxOk 5
      ⟨423, 424, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_28 :
    b5bm_01ba_odBoxOk 5
      ⟨424, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_29 :
    b5bm_01ba_odBoxOk 5
      ⟨425, 426, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_30 :
    b5bm_01ba_odBoxOk 5
      ⟨426, 427, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_31 :
    b5bm_01ba_odBoxOk 5
      ⟨427, 428, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_32 :
    b5bm_01ba_odBoxOk 5
      ⟨428, 429, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_33 :
    b5bm_01ba_odBoxOk 5
      ⟨429, 430, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_34 :
    b5bm_01ba_odBoxOk 5
      ⟨430, 431, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_35 :
    b5bm_01ba_odBoxOk 5
      ⟨431, 432, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_36 :
    b5bm_01ba_odBoxOk 5
      ⟨432, 433, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_37 :
    b5bm_01ba_odBoxOk 5
      ⟨433, 434, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_38 :
    b5bm_01ba_odBoxOk 5
      ⟨434, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_39 :
    b5bm_01ba_odBoxOk 5
      ⟨435, 436, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_40 :
    b5bm_01ba_odBoxOk 5
      ⟨436, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_41 :
    b5bm_01ba_odBoxOk 5
      ⟨437, 438, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_42 :
    b5bm_01ba_odBoxOk 5
      ⟨438, 439, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_43 :
    b5bm_01ba_odBoxOk 5
      ⟨878, 879, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_44 :
    b5bm_01ba_odBoxOk 5
      ⟨879, 880, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_45 :
    b5bm_01ba_odBoxOk 5
      ⟨880, 881, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_46 :
    b5bm_01ba_odBoxOk 5
      ⟨881, 882, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_47 :
    b5bm_01ba_odBoxOk 5
      ⟨882, 883, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_48 :
    b5bm_01ba_odBoxOk 5
      ⟨883, 884, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_49 :
    b5bm_01ba_odBoxOk 5
      ⟨884, 885, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_50 :
    b5bm_01ba_odBoxOk 5
      ⟨885, 886, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_51 :
    b5bm_01ba_odBoxOk 5
      ⟨886, 887, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_52 :
    b5bm_01ba_odBoxOk 5
      ⟨887, 888, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_53 :
    b5bm_01ba_odBoxOk 5
      ⟨888, 889, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_54 :
    b5bm_01ba_odBoxOk 5
      ⟨889, 890, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_55 :
    b5bm_01ba_odBoxOk 5
      ⟨890, 891, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_56 :
    b5bm_01ba_odBoxOk 5
      ⟨891, 892, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_57 :
    b5bm_01ba_odBoxOk 5
      ⟨892, 893, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_58 :
    b5bm_01ba_odBoxOk 5
      ⟨893, 894, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_59 :
    b5bm_01ba_odBoxOk 5
      ⟨894, 895, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_60 :
    b5bm_01ba_odBoxOk 5
      ⟨895, 896, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_61 :
    b5bm_01ba_odBoxOk 5
      ⟨896, 897, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_62 :
    b5bm_01ba_odBoxOk 5
      ⟨897, 898, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_63 :
    b5bm_01ba_odBoxOk 5
      ⟨449, 450, 64, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_64 :
    b5bm_01ba_odBoxOk 5
      ⟨450, 451, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_65 :
    b5bm_01ba_odBoxOk 5
      ⟨451, 452, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_66 :
    b5bm_01ba_odBoxOk 5
      ⟨452, 453, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_67 :
    b5bm_01ba_odBoxOk 5
      ⟨453, 454, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_68 :
    b5bm_01ba_odBoxOk 5
      ⟨454, 455, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_69 :
    b5bm_01ba_odBoxOk 5
      ⟨455, 456, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_70 :
    b5bm_01ba_odBoxOk 5
      ⟨456, 457, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_71 :
    b5bm_01ba_odBoxOk 5
      ⟨457, 459, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_72 :
    b5bm_01ba_odBoxOk 5
      ⟨459, 461, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_73 :
    b5bm_01ba_odBoxOk 5
      ⟨461, 463, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_74 :
    b5bm_01ba_odBoxOk 5
      ⟨463, 465, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_75 :
    b5bm_01ba_odBoxOk 5
      ⟨465, 467, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_76 :
    b5bm_01ba_odBoxOk 5
      ⟨467, 469, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_77 :
    b5bm_01ba_odBoxOk 5
      ⟨469, 471, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_78 :
    b5bm_01ba_odBoxOk 5
      ⟨471, 473, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_79 :
    b5bm_01ba_odBoxOk 5
      ⟨473, 477, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_80 :
    b5bm_01ba_odBoxOk 5
      ⟨477, 481, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_81 :
    b5bm_01ba_odBoxOk 5
      ⟨481, 485, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_82 :
    b5bm_01ba_odBoxOk 5
      ⟨485, 489, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_83 :
    b5bm_01ba_odBoxOk 5
      ⟨489, 493, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_84 :
    b5bm_01ba_odBoxOk 5
      ⟨493, 497, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_85 :
    b5bm_01ba_odBoxOk 5
      ⟨497, 501, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_86 :
    b5bm_01ba_odBoxOk 5
      ⟨501, 505, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_87 :
    b5bm_01ba_odBoxOk 5
      ⟨505, 509, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_88 :
    b5bm_01ba_odBoxOk 5
      ⟨509, 517, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_89 :
    b5bm_01ba_odBoxOk 5
      ⟨517, 525, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_90 :
    b5bm_01ba_odBoxOk 5
      ⟨525, 533, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_91 :
    b5bm_01ba_odBoxOk 5
      ⟨533, 541, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_92 :
    b5bm_01ba_odBoxOk 5
      ⟨541, 549, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_93 :
    b5bm_01ba_odBoxOk 5
      ⟨549, 557, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_94 :
    b5bm_01ba_odBoxOk 5
      ⟨557, 565, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_95 :
    b5bm_01ba_odBoxOk 5
      ⟨565, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_96 :
    b5bm_01ba_odBoxOk 5
      ⟨573, 581, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_97 :
    b5bm_01ba_odBoxOk 5
      ⟨581, 589, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_98 :
    b5bm_01ba_odBoxOk 5
      ⟨589, 597, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_99 :
    b5bm_01ba_odBoxOk 5
      ⟨597, 613, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_100 :
    b5bm_01ba_odBoxOk 5
      ⟨613, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_101 :
    b5bm_01ba_odBoxOk 5
      ⟨629, 645, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_102 :
    b5bm_01ba_odBoxOk 5
      ⟨645, 661, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_103 :
    b5bm_01ba_odBoxOk 5
      ⟨661, 677, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_104 :
    b5bm_01ba_odBoxOk 5
      ⟨677, 693, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_105 :
    b5bm_01ba_odBoxOk 5
      ⟨693, 709, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_106 :
    b5bm_01ba_odBoxOk 5
      ⟨709, 725, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_107 :
    b5bm_01ba_odBoxOk 5
      ⟨725, 741, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_108 :
    b5bm_01ba_odBoxOk 5
      ⟨741, 757, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_109 :
    b5bm_01ba_odBoxOk 5
      ⟨757, 773, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_110 :
    b5bm_01ba_odBoxOk 5
      ⟨773, 789, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_111 :
    b5bm_01ba_odBoxOk 5
      ⟨789, 805, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_112 :
    b5bm_01ba_odBoxOk 5
      ⟨805, 821, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_113 :
    b5bm_01ba_odBoxOk 5
      ⟨821, 837, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_114 :
    b5bm_01ba_odBoxOk 5
      ⟨837, 869, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_115 :
    b5bm_01ba_odBoxOk 5
      ⟨869, 901, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_116 :
    b5bm_01ba_odBoxOk 5
      ⟨901, 933, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_117 :
    b5bm_01ba_odBoxOk 5
      ⟨933, 965, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_118 :
    b5bm_01ba_odBoxOk 5
      ⟨965, 997, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_119 :
    b5bm_01ba_odBoxOk 5
      ⟨997, 1029, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_120 :
    b5bm_01ba_odBoxOk 5
      ⟨1029, 1061, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_121 :
    b5bm_01ba_odBoxOk 5
      ⟨1061, 1093, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_122 :
    b5bm_01ba_odBoxOk 5
      ⟨1093, 1125, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_123 :
    b5bm_01ba_odBoxOk 5
      ⟨1125, 1157, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_124 :
    b5bm_01ba_odBoxOk 5
      ⟨1157, 1189, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_125 :
    b5bm_01ba_odBoxOk 5
      ⟨1189, 1221, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_126 :
    b5bm_01ba_odBoxOk 5
      ⟨1221, 1253, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_127 :
    b5bm_01ba_odBoxOk 5
      ⟨1253, 1285, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_128 :
    b5bm_01ba_odBoxOk 5
      ⟨1285, 1349, 64, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_129 :
    b5bm_01ba_odBoxOk 5
      ⟨1349, 1413, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_130 :
    b5bm_01ba_odBoxOk 5
      ⟨1413, 1477, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_131 :
    b5bm_01ba_odBoxOk 5
      ⟨1477, 1541, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_132 :
    b5bm_01ba_odBoxOk 5
      ⟨1541, 1605, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_133 :
    b5bm_01ba_odBoxOk 5
      ⟨1605, 1669, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_134 :
    b5bm_01ba_odBoxOk 5
      ⟨1669, 1733, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_135 :
    b5bm_01ba_odBoxOk 5
      ⟨1733, 1797, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_136 :
    b5bm_01ba_odBoxOk 5
      ⟨1797, 1861, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_137 :
    b5bm_01ba_odBoxOk 5
      ⟨1861, 1925, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_138 :
    b5bm_01ba_odBoxOk 5
      ⟨1925, 2053, 64, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_139 :
    b5bm_01ba_odBoxOk 5
      ⟨2053, 2181, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_140 :
    b5bm_01ba_odBoxOk 5
      ⟨2181, 2309, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_141 :
    b5bm_01ba_odBoxOk 5
      ⟨2309, 2437, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_142 :
    b5bm_01ba_odBoxOk 5
      ⟨2437, 2565, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_143 :
    b5bm_01ba_odBoxOk 5
      ⟨2565, 2693, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_144 :
    b5bm_01ba_odBoxOk 5
      ⟨2693, 2821, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_145 :
    b5bm_01ba_odBoxOk 5
      ⟨5642, 5893, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_146 :
    b5bm_01ba_odBoxOk 5
      ⟨5893, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01ba_pPos b5bm_01ba_pNeg b5bm_01ba_pPosCol b5bm_01ba_pNegCol
      10361 10368 27745 27755 20000 5
      48 1
      895 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01ba_pPos b5bm_01ba_pNeg b5bm_01ba_pPosCol b5bm_01ba_pNegCol
      10361 10368 27745 27755 20000 5
      48 1
      6 1 (b5bm_01ba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_59 <|
  hr
private theorem b5bm_01ba_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01ba_pPos b5bm_01ba_pNeg b5bm_01ba_pPosCol b5bm_01ba_pNegCol
      10361 10368 27745 27755 20000 5
      48 1
      1029 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01ba_pPos b5bm_01ba_pNeg b5bm_01ba_pPosCol b5bm_01ba_pNegCol
      10361 10368 27745 27755 20000 5
      48 1
      895 128 (b5bm_01ba_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_119 <|
  hr
private theorem b5bm_01ba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01ba_pPos b5bm_01ba_pNeg b5bm_01ba_pPosCol b5bm_01ba_pNegCol
      10361 10368 27745 27755 20000 5
      48 1
      1029 64 b5bm_01ba_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od5_146 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bm_01ba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01ba_pPos b5bm_01ba_pNeg b5bm_01ba_pPosCol b5bm_01ba_pNegCol
      10361 10368 27745 27755 20000 5
      48 1
      6 1 b5bm_01ba_od5_boxes = true :=
  b5bm_01ba_od5_ok_s0 <|
  b5bm_01ba_od5_ok_s1 <|
  b5bm_01ba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
